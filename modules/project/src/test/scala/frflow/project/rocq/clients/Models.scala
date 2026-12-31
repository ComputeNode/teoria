package frflow.project.rocq.clients

/** Members of Scala's library that run a function they are given, written as plain Scala. Each is read from its
  * TASTy as the programs are, and stands for the library's member where the code is normalised
  * (`Normalize.standing`, `ModelsSuite.stands`): a call of the member runs this code. `ModelsSuite` compares
  * each with the member it stands for, on the JVM. The object holds nothing: its initialiser is run where a
  * program first calls one of its methods.
  */
object Models:
  /** `xs.foldLeft(z)(f)`: `f` of what is folded so far and each item, in order. */
  def foldLeft[A, B](xs: List[A], z: B, f: (B, A) => B): B =
    var folded = z
    var rest = xs
    while rest.nonEmpty do
      folded = f(folded, rest.head)
      rest = rest.tail
    folded
