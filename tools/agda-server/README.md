# One loaded Agda for many checks (experiment, 24 December 2026)

`agda-server PIPE WARM.agda` loads the imports of `WARM.agda` once and checks each requested file in a forked child.
`agda-ask RUNDIR FILE...` sends files and returns the exit codes of `agda-check.sh`: 0 passed, 42 error, 251 out of memory,
124 time limit. 69 means that no server runs.

- **Build.** `build-server.sh` links the Agda library of revision 281cb2a545 from the cabal store. The installed compiler is
  not changed.
- **Tests.** `correct.sh` compares the answers with the normal Agda in two worktrees; `test-server.sh` covers errors, memory and
  the time limit. Both, and `bench.py`, expect a copy of agda-tensor-geometry with its `_build` in `tree/`.
- **Measurement.** `bench.out`: six modules at once take 28 s and 2.4 GB, after 7 s of loading. Six separate Agda processes take
  29 s and 7.7 GB.
- **Four agents (27 December).** Four copies of the library, 16 checks, four at a time. Shared: 27.6 and 23.5 s, 3.2 GB.
  Separate Agda processes: 46.4 and 42.2 s, 3.7 GB. The server first loads 153 often imported modules (16 to 31 s, 2.3 GB).
- **Passing a change on.** After copying a source and its `.agdai` file to another copy, a client there checks without
  rechecking the changed module, with the server and with the normal Agda. An old interface with a new source is rechecked.
  A changed module that the server has loaded is rechecked only in the copy that changed it.
- **Why sharing is sound.** Agda uses a loaded module only after comparing its hash with the interface file, and its source
  hash with the source, under the include directories of the request.

Not done: use from `agda-check.sh`; when to reload after many imports have changed; choice of the warm file. Modules merged
into `develop` must still pass the normal Agda.
