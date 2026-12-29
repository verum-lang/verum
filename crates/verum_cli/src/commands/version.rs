// Version command

use crate::{build_identity::BUILD_IDENTITY, error::Result};
use colored::Colorize;

pub fn execute(verbose: bool) -> Result<()> {
    println!(
        "{} {}",
        "verum".cyan().bold(),
        env!("CARGO_PKG_VERSION").green()
    );

    if verbose {
        println!();
        println!("{}", "Build information:".bold());
        println!("  Commit:       {}", BUILD_IDENTITY.git_sha);
        println!("  Built at (Unix seconds): {}", BUILD_IDENTITY.timestamp);
        println!("  Worktree:     {}", BUILD_IDENTITY.git_dirty);
        println!("  Rust version: {}", BUILD_IDENTITY.rustc);
        #[cfg(feature = "embedded-aot")]
        println!("  LLVM version: {}", verum_codegen::llvm::LLVM_VERSION);
        println!("  Target:       {}", BUILD_IDENTITY.target);
        println!();
        println!("{}", "Capabilities:".bold());
        #[cfg(feature = "embedded-aot")]
        println!("  AOT backend:    {}", "LLVM".green());
        #[cfg(not(feature = "embedded-aot"))]
        println!("  AOT backend:    external (verum-aot)");
        println!("  Interpreter:    {}", "VBC Tier 0".green());
        #[cfg(feature = "embedded-aot")]
        println!("  GPU backend:    {}", "MLIR (optional)".yellow());
        #[cfg(feature = "embedded-verify")]
        println!("  Proof engine:   {}", "Verum formal verifier".green());
        #[cfg(not(feature = "embedded-verify"))]
        println!("  Proof engine:   external (verum-verify)");
        println!(
            "  Verification:   {}",
            "refinement + dependent types".green()
        );
        println!();
        println!("{}", "Verum Language Platform".bold());
    }

    Ok(())
}
