# outward-cli

The command-line tool of [outward](https://github.com/chambersmason/outward): prove
polynomial and rational inequalities on boxes and write certificates that replay in exact
rational arithmetic.

```console
$ outward prove spec.json cert.json      # prove a statement, write a certificate
$ outward verify cert.json               # quick re-check in outward-rounded doubles
$ python3 replay.py cert.json            # the independent exact replay (python/replay.py)
$ outward assemble template.py problem.py out-dir   # build and run a certificate script
$ outward help
```

See the main README of the repository for the specification format, examples and the
soundness notes.
