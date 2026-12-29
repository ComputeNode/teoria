# scodec-bits: two proofs about a library's code

This example is two proofs about code FrFlow did not write and no model describes, of scodec-bits 1.2.4
(`org.scodec:scodec-bits_3:1.2.4`): `ByteVector.View.foreach`, and `Bases.Alphabets.Truthy.toIndex`. It has no
model in Scala, no nodes and no ledger. Each statement is written in Rocq, by hand, over the code FrFlow reads
from the jar. The second rests on what is stated, in Scala, of two definitions of Scala's library.

## `View.foreach`

```scala
def foreach(f: F1BU): Unit = {
  var i = 0L
  while (i < size) {
    f(at(offset + i))
    i += 1
  }
}
```

### What is proven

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

## `Truthy.toIndex`

```scala
def toIndex(c: Char) = c match {
  case 't' | 'T'            => 0
  case 'f' | 'F'            => 1
  case c if ignore(c)       => Bases.IgnoreChar
  case HexBinCommentChar(_) => Bases.IgnoreRestOfLine
  case _                    => throw new IllegalArgumentException
}
def ignore(c: Char) = c.isWhitespace || c == '_'
```

`c.isWhitespace` is two calls of Scala's library: `Predef.charWrapper(c)`, then `isWhitespace` of what that
gives. FrFlow's meaning of code computes neither. What is stated of them is written in Scala, in the suite:

```scala
private val stated: List[OutsideFunction] = List(
  Outside.taken((c: Char) => Predef.charWrapper(c)),
  Outside.function((c: scala.runtime.RichChar) => c.isWhitespace)("whitespace"))
```

- The first says `charWrapper` returns the character it took, and changes nothing.
- The second says `isWhitespace` returns, changes nothing, and what it returns is some function of the
  character, named `whitespace`. Nothing else is said of that function.

The suite generates `Scodec/Outside.v` from it: a class `stated` of a library, with the function `whitespace`
and the two statements (`docs/SEMANTICS.md`, section 7.1).

### What is proven

`rocq/Scodec/Truthy.v`, for any library with an instance of `stated`:

- `ignore_gives`: `ignore(c)` returns whether `whitespace c` or `c` is `_`, and changes nothing.
- `comment_char`: `HexBinCommentChar.unapply(c)` returns `Some(c)` where `c` is `#`, `;` or `|`, else `None`.
- `toIndex_other`: for a character that is none of `t`, `T`, `f`, `F`, in a state where the object `Bases` is
  initialised: `toIndex(c)` returns `Bases.IgnoreChar` where `whitespace c` or `c` is `_`; else
  `Bases.IgnoreRestOfLine` where `c` begins a comment; else it throws `IllegalArgumentException`. The state is
  left as it was.

The proof is in the total judgment with the rules that have no ownership (`docs/SEMANTICS.md`, section 11.3).
Each of the two calls of the library is passed by its statement. It takes about 6 s.

## What is read and what is generated

`frflow.project.rocq.ScodecSuite` reads the 15 TASTy files of the jar and generates, in a directory of its own:

| file | contents |
|---|---|
| `Scodec/Tree_*.v` | the tree of each TASTy file |
| `Scodec/Functions.v` | the 1,191 functions of the jar, as statements in A-normal form |
| `Scodec/Code.v` | the table of the jar's classes, computed from the trees, and what is known of the classes they mention |
| `Scodec/Outside.v` | what is stated of the two definitions of Scala's library, from the statements in Scala |

None of these is kept in the repository. The suite then has Rocq check `View.v` and `Truthy.v` over them. It is
one of the suites `sbt rocqTest` runs. `View.v` needs Iris (`bin/setup-iris.sh`) and is skipped without it;
`Truthy.v` does not.

## What is not proven

- Nothing is proven of any other function of scodec-bits.
- Scala's library is not shown to do what is stated of `charWrapper` and `isWhitespace`. The statements are
  assumed.
- No `at` and no `f` of scodec-bits is shown to have the triples the statement takes. They are the statement's
  premises.
- The machine the statement is about is not proven to be the JVM.
