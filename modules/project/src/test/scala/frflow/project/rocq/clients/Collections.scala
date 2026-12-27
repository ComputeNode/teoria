package frflow.project.rocq.clients

/** Programs of one thread over the lists, vectors, sets and maps of Scala's library that do not change: each
  * answers a number, a digit for each thing the code found. They test what Rocq says the library's members mean
  * (`FrFlow/Scala/LibraryCollections.v`): the JVM and that meaning must give the same (`OxRunSuite`).
  */
object Collections:
  private def digit(b: Boolean): Int = if b then 1 else 0

  /** A number the compiler does not compute with before the code runs. */
  private def int(n: Int): Int = n

  /** A list built: an element before, one after, two lists joined. */
  def listBuilt(): Int =
    val xs = int(1) :: int(2) :: Nil
    val ys = List(int(3), int(4))
    digit(xs == List(1, 2)) * 100000 + digit((xs ::: ys) == List(1, 2, 3, 4)) * 10000 +
      digit((xs ++ ys) == List(1, 2, 3, 4)) * 1000 + digit((xs :+ 9) == List(1, 2, 9)) * 100 +
      digit((9 +: xs) == List(9, 1, 2)) * 10 + digit(xs.appended(9) == List(1, 2, 9) && xs.prepended(9).head == 9)

  /** A list asked: its elements by place, its ends, its size. */
  def listAsked(): Int =
    val xs = List(int(5), int(6), int(7))
    val none: List[Int] = xs.filter(x => x > 9)
    digit(xs(0) == 5 && xs(2) == 7) * 100000 + digit(xs.head == 5 && xs.tail == List(6, 7)) * 10000 +
      digit(xs.headOption == Some(5) && none.headOption.isEmpty) * 1000 +
      digit(xs.nonEmpty && !xs.isEmpty && none.isEmpty && !none.nonEmpty) * 100 +
      digit(xs.length == 3 && xs.size == 3 && none.length == 0) * 10 + digit(xs.reverse == List(7, 6, 5))

  /** A list asked for what it has not: its head and its tail when empty, an element past its end. */
  def listMissing(): Int =
    val none: List[Int] = List(int(1)).filter(x => x > 9)
    val head = try none.head catch case _: NoSuchElementException => 7
    val tail = try none.tail.length catch case _: UnsupportedOperationException => 7
    val past = try List(int(1))(3) catch case _: IndexOutOfBoundsException => 7
    digit(head == 7) * 100 + digit(tail == 7) * 10 + digit(past == 7)

  /** A list gone through with a function: in order, each element once. */
  def listThrough(): Int =
    val xs = List(int(1), int(2), int(3))
    var seen = 0
    xs.foreach(x => seen = seen * 10 + x)
    digit(seen == 123) * 100000 + digit(xs.map(x => x * 2) == List(2, 4, 6)) * 10000 +
      digit(xs.flatMap(x => List(x, x)) == List(1, 1, 2, 2, 3, 3)) * 1000 +
      digit(xs.filter(x => x != 2) == List(1, 3) && xs.find(x => x > 1) == Some(2)) * 100 +
      digit(xs.exists(x => x == 3) && !xs.exists(x => x == 4) && xs.forall(x => x > 0) && !xs.forall(x => x > 1)) * 10 +
      digit(xs.foldLeft(0)((sum, x) => sum * 10 + x) == 123 && xs.contains(2) && !xs.contains(4))

  /** A list as another collection, and back. */
  def listAs(): Int =
    val xs = List(int(1), int(2))
    digit(xs.toVector == Vector(1, 2)) * 100 + digit(xs.toList == xs && xs.toSeq == xs) * 10 +
      digit(xs.toVector.toList == xs)

  /** A vector: built, asked, gone through. */
  def vectors(): Int =
    val v = Vector(int(1), int(2), int(3))
    digit((v :+ 4) == Vector(1, 2, 3, 4) && (0 +: v) == Vector(0, 1, 2, 3)) * 100000 +
      digit((v ++ Vector(4)) == Vector(1, 2, 3, 4)) * 10000 + digit(v(1) == 2 && v.head == 1 && v.size == 3) * 1000 +
      digit(v.tail == Vector(2, 3) && v.reverse == Vector(3, 2, 1)) * 100 +
      digit(v.map(x => x + 1) == Vector(2, 3, 4) && v.filter(x => x > 1) == Vector(2, 3)) * 10 +
      digit(v.toList == List(1, 2, 3) && v.take(2) == Vector(1, 2) && v.drop(2) == Vector(3))

  /** A set: an element is in it once, whatever is added; taking one out that is not in it changes nothing. */
  def sets(): Int =
    val s = Set(int(1), int(2))
    digit(s.contains(1) && !s.contains(3)) * 100000 + digit((s + 3).size == 3 && (s + 2).size == 2) * 10000 +
      digit((s - 1).size == 1 && (s - 9).size == 2) * 1000 +
      digit(s.incl(3).contains(3) && !s.excl(1).contains(1)) * 100 +
      digit(s == Set(2, 1) && (s + 2) == s) * 10 + digit(s.size == 2 && s.nonEmpty && (s - 1 - 2).isEmpty)

  /** A map: a key has one value, the last given; one taken out is not there. */
  def maps(): Int =
    val m = Map((int(1), int(10)), (int(2), int(20)))
    val missing = try m(9) catch case _: NoSuchElementException => 7
    digit(m.get(1) == Some(10) && m.get(9).isEmpty) * 100000 + digit(m.contains(2) && !m.contains(9)) * 10000 +
      digit(m(2) == 20 && missing == 7) * 1000 + digit(m.getOrElse(1, 0) == 10 && m.getOrElse(9, 0) == 0) * 100 +
      digit(m.updated(1, 11).get(1) == Some(11) && m.updated(3, 30).get(3) == Some(30)) * 10 +
      digit((m + ((1, 12)))(1) == 12) * 1000000 +
      digit(m.removed(1).get(1).isEmpty && (m - 2).contains(1) && !(m - 2).contains(2))
