# The last batch recorded before interruption

**[Directly Observed]** This supplement preserves the raw output fetched after the remote sandbox stopped. The [collector output](entrypoint.log) is 313,825 bytes. It consists of a 199-byte input header, the exact 312,114 bytes of the [worker snapshot](../K496/replay.log) and nine later heartbeats totaling 1,512 bytes. The last sample is at 23,893 worker seconds. The [collection record](../K496/closed.txt) says the sandbox exited with status 137. It gives no specific cause.

To check the archived records, run the following command from this directory. The [script](ReadProgress.py.txt) needs Python 3.9 or later and the adjacent K496 folder.

```
python3 -B -I ReadProgress.py.txt
```

**Expected exit code 3** means the interruption and the recorded counts match. Exit code 1 means the files or their contents failed a check. The script’s SHA-256 is `a38422a5639049902f58ba0796519ac1c245f29ab8bbb1e1c6e905d45e5edb39`.

**[Structural]** After removing progress lines, the embedded partial checker text is 184,586 bytes with SHA-256 `d9258f1ee037abc5c9e025c3c828d06b2abf46210bb56c3832d2852325565ac3`. There are 768 complete start and verification pairs and one further start. The last confirmed count is 597,981 of 1,491,852 scheduled entries. Six initialization entries are tracked separately. The last start states the first and last seeds of batch 769. It does not reveal which declaration was being processed.

These are checks of the recorded bytes and progress, with no claim that the records authenticate themselves. A full checker log, a final success line and an individual error report are all absent. No proof was inferred from the incomplete sequence. For prior checks and the trust boundary, see the [joint replay guide](../K496/README.md).
