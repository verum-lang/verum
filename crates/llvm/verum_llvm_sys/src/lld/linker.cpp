// verum_lld - C++ compiler-host wrapper for LLVM's in-process LLD linker.
//
// Compiler-host binding only; never implements any Verum runtime operation.
// Uses lld::lldMain (which handles CrashRecoveryContext and
// CommonLinkerContext cleanup) serialized behind a process-wide mutex because
// LLD stores active linker context in process-global state.

#include "lld/Common/Driver.h"
#include "lld/Common/Version.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/raw_ostream.h"

#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <string_view>

static_assert(std::string_view(LLD_VERSION_STRING) == LLVM_VERSION_STRING,
              "the installed LLD headers do not match the installed LLVM");

#ifdef LLD_HAS_ELF
LLD_HAS_DRIVER(elf)
#endif

#ifdef LLD_HAS_MACHO
LLD_HAS_DRIVER(macho)
#endif

#ifdef LLD_HAS_COFF
LLD_HAS_DRIVER(coff)
#endif

#ifdef LLD_HAS_WASM
LLD_HAS_DRIVER(wasm)
#endif

static std::mutex g_lld_mutex;

// Link result structure shared with Rust FFI (#[repr(C)]).
struct LinkResult {
    bool success;
    char* stdout_data;
    size_t stdout_size;
    char* stderr_data;
    size_t stderr_size;
};

static char* copy_c_buffer(const std::string& src, size_t* out_size) {
    char* buf = static_cast<char*>(std::malloc(src.size() + 1));
    if (!buf) {
        *out_size = 0;
        return nullptr;
    }
    if (!src.empty()) {
        std::memcpy(buf, src.data(), src.size());
    }
    buf[src.size()] = '\0';
    *out_size = src.size();
    return buf;
}

static bool run_lld_locked(
    const char** argv,
    size_t argc,
    lld::Flavor flavor,
    lld::Driver driver,
    LinkResult* result
) {
    if (!result) return false;
    result->success = false;
    result->stdout_data = nullptr;
    result->stdout_size = 0;
    result->stderr_data = nullptr;
    result->stderr_size = 0;

    if (!argv || argc == 0) {
        std::string err = "LLD called with empty argv\n";
        result->stderr_data = copy_c_buffer(err, &result->stderr_size);
        return false;
    }

    std::lock_guard<std::mutex> lock(g_lld_mutex);

    // LLD's driver contract forbids re-entry after a failed recovery.
    // Keep this flag under the same process-wide mutex as lldMain.
    static bool reusable = true;
    if (!reusable) {
        result->stderr_data = copy_c_buffer(
            "LLD requires a fresh compiler process after a failed recovery\n",
            &result->stderr_size);
        return false;
    }

    llvm::SmallVector<const char*, 64> args(argv, argv + argc);
    std::string out_str;
    std::string err_str;
    llvm::raw_string_ostream out_os(out_str);
    llvm::raw_string_ostream err_os(err_str);

    lld::DriverDef drivers[] = {{flavor, driver}};
    lld::Result res = lld::lldMain(args, out_os, err_os, drivers);
    out_os.flush();
    err_os.flush();

    if (!res.canRunAgain) {
        reusable = false;
        if (!err_str.empty() && err_str.back() != '\n') {
            err_str.push_back('\n');
        }
        err_str.append("LLD reported non-reentrant state after link\n");
    }

    bool ok = (res.retCode == 0) && res.canRunAgain;
    result->success = ok;
    result->stdout_data = copy_c_buffer(out_str, &result->stdout_size);
    result->stderr_data = copy_c_buffer(err_str, &result->stderr_size);
    return ok;
}

extern "C" {

void verum_lld_init() {}

void verum_lld_free_result(LinkResult* result) {
    if (!result) return;
    if (result->stdout_data) {
        std::free(result->stdout_data);
        result->stdout_data = nullptr;
    }
    if (result->stderr_data) {
        std::free(result->stderr_data);
        result->stderr_data = nullptr;
    }
    result->stdout_size = 0;
    result->stderr_size = 0;
}

#ifdef LLD_HAS_ELF
bool verum_lld_link_elf(const char** argv, size_t argc, LinkResult* result) {
    return run_lld_locked(argv, argc, lld::Gnu, &lld::elf::link, result);
}
#endif

#ifdef LLD_HAS_MACHO
bool verum_lld_link_macho(const char** argv, size_t argc, LinkResult* result) {
    return run_lld_locked(argv, argc, lld::Darwin, &lld::macho::link, result);
}
#endif

#ifdef LLD_HAS_COFF
bool verum_lld_link_coff(const char** argv, size_t argc, LinkResult* result) {
    return run_lld_locked(argv, argc, lld::WinLink, &lld::coff::link, result);
}
#endif

#ifdef LLD_HAS_WASM
bool verum_lld_link_wasm(const char** argv, size_t argc, LinkResult* result) {
    return run_lld_locked(argv, argc, lld::Wasm, &lld::wasm::link, result);
}
#endif

const char* verum_lld_version() {
    // Query liblldCommon itself. The headers alone cannot identify the
    // library the final host executable actually linked.
    static const std::string version = lld::getLLDVersion();
    return version.c_str();
}

} // extern "C"
