# scodec-bits: a proof about a library's code

This example is a proof about code FrFlow did not write and no model describes: `ByteVector.View.foreach` of
scodec-bits 1.2.4 (`org.scodec:scodec-bits_3:1.2.4`). It has no model in Scala, no nodes and no ledger. The
statement is written in Rocq, by hand, over the code FrFlow reads from the jar.

```scala
def foreach(f: F1BU): Unit = {
  var i = 0L
  while (i < size) {
    f(at(offset + i))
    i += 1
  }
}
```

## What is proven

`rocq/Scodec/View.v`, `foreach_feeds`: a call of `foreach` on a view ends, and has given the function `f` each
byte of the view, in order.

- The view is an object with the fields `at`, `offset` and `size`. The proof is given any share of it, since
  the view is only read.
- `at` is any object whose `apply(j)` gives the byte at `j` (`at_gives`).
- `f` is any object with this triple (`f_takes`): given what `f` owns after `k` bytes (`Fed k`), `f.apply` of
  the next byte returns and leaves what `f` owns after `k + 1` (`Fed (S k)`).
- The result: `foreach` returns, the view is as it was, and `f` owns `Fed n` for a view of `n` bytes.

The proof is in the total judgment of the separation logic (`docs/SEMANTICS.md`, section 11.2). Each of the two
calls in the loop is passed by the triple of what is called. The view and the loop's variable are kept across
the call of `f` because `f` is not given them; no hypothesis says that `f` leaves them alone.

## What is read and what is generated

`frflow.project.rocq.ScodecSuite` reads the 15 TASTy files of the jar and generates, in a directory of its own:

| file | contents |
|---|---|
| `Scodec/Tree_*.v` | the tree of each TASTy file |
| `Scodec/Functions.v` | the 1,191 functions of the jar, as statements in A-normal form |
| `Scodec/Code.v` | the table of the jar's classes, computed from the trees, and what is known of the classes they mention |

None of these is kept in the repository. The suite then has Rocq check `View.v` over them. It is one of the
suites `sbt rocqTest` runs, and needs Iris (`bin/setup-iris.sh`).

## What is not proven

- Nothing is proven of any other function of scodec-bits.
- No `at` and no `f` of scodec-bits is shown to have the triples the statement takes. They are the statement's
  premises.
- The machine the statement is about is not proven to be the JVM.
