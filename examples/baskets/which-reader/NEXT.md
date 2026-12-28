# Which evidence can the next reviewer use?

[Inspector](index.html) · [Argument](ARGUMENT.md)

Imagine two businesses exchanging the same answer. One wants to check the arithmetic. The other wants to know whether its chosen build performed the work on this particular request.

The first can replay the arithmetic. For the second, keep the following distinct.

| Record | Question it helps answer |
| --- | --- |
| Historical manifest and source reference | Which earlier material does the receipt cite? |
| Source revision, dependencies, build settings and measured artifact | Which builds could have produced this main file? |
| Observed launch, exact input and operation, output and exit status | What ran for this exchange, under the observer’s assumptions? |
| Link from the selected build to this launch | Which origin, if several produce the same artifact? |

An observer chosen by the recipient could keep only a private process log and report the result of an agreed check. A fresh challenge is useful only if its use is actually tied to that check. Appending a new identifier to old output leaves the old history possible. This basket does not implement a public trust service.

## Unresolved

Which statements can a reviewer establish if the builder and the launch observer share a source of error? Can a reviewer check that an approved build ran without learning which member of an approved set it was?
