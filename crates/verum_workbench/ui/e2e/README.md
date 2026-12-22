# Studio acceptance against packaged binaries

Run this check after changing the editor, proof inspector, operation history,
agent dialogs or their host protocols. It launches temporary local workspaces,
isolated Chromium profiles and the same executables a user would launch.
The Chromium executable must support headless mode and the debugging pipe.
The conversation fixtures also need Python 3 and Node on PATH.

From the repository root, set `CARGO_TARGET_DIR` to the absolute path of a
private build directory and `CHROMIUM` to the browser executable. Build the UI
before compiling the binaries that embed it.

```sh
(cd crates/verum_workbench/ui && npm ci && npm run check && npm test && npm run build)
cargo build --locked --release -p verum_cli --bin verum \
  -p verum_workbench --bin verum-studio \
  -p verum_source_proof --bin verum-source-replay
cd crates/verum_workbench/ui
npm run --silent test:packaged -- "$CARGO_TARGET_DIR/release" "$CHROMIUM" \
  > "$CARGO_TARGET_DIR/studio-acceptance.json"
```

The report identifies all four executable files by path and SHA-256. It records
the elapsed time, exit code and termination signal for each suite. Scenario
logs go to stderr. A missing executable, interrupted suite or failing assertion
fails the command. The default server startup budget is 15 seconds.
`VERUM_STUDIO_E2E_STARTUP_MS` changes only that budget.

| Suite | What to check when it fails |
| --- | --- |
| Operation history | Check a module, filter results, reset the filters, navigate by keyboard, edit the source and inspect the revision label. Hold the actual declaration analysis response. Verify the theorem, follow its receipt, change the proof and observe rejection. Run an unsaved script and switch parsing modes. |
| Diagnostics | Review Unicode offsets, cross-file navigation, fixes, stale edits and the location of the same diagnostic from Check and Run. |
| Conversations | Switch between author and reviewer while a proposal is pending. Check the handling of a late response after cancellation, exact handoff content and the archive after a restart. |

The operation suite uses the native source replay worker. A suggestion or a
draft with no remaining goals cannot satisfy the verification assertion.
The conversation suite uses deterministic local provider fixtures. Live
provider availability, credentials and model quality are outside this check.
