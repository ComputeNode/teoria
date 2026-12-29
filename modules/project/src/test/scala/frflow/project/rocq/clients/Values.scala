package frflow.project.rocq.clients

/** Programs of one thread over the numbers, truth values, options, eithers and tuples of Scala's library: each
  * answers a number, a digit for each thing the code found. They test what Rocq says the library's members mean
  * (`FrFlow/Scala/LibraryValues.v`, `LibraryCollections.v`): the JVM and that meaning must give the same
  * (`OxRunSuite`).
  */
object Values:
  private def digit(b: Boolean): Int = if b then 1 else 0

  /** A number the compiler does not compute with before the code runs. */
  private def int(n: Int): Int = n
  private def long(n: Long): Long = n
  private def char(c: Char): Char = c

  /** `Int`: sums, differences, products, the opposite. */
  def intSums(): Int =
    val a = int(7)
    val b = int(5)
    digit(a + b == 12) * 1000 + digit(a - b == 2) * 100 + digit(a * b == 35) * 10 + digit(-a + b == -2)

  /** `Int`: a quotient is cut towards zero, and a remainder has the sign of what is divided. */
  def intDivision(): Int =
    val a = int(7)
    val n = int(-7)
    digit(a / 2 == 3) * 1000 + digit(n / 2 == -3) * 100 + digit(a % 3 == 1) * 10 + digit(n % 3 == -1)

  /** `Int`: the order, the larger and the smaller of two. */
  def intOrder(): Int =
    val a = int(7)
    val b = int(5)
    digit(b < a && !(a < a)) * 100000 + digit(a <= a && !(a <= b)) * 10000 + digit(a > b && !(a > a)) * 1000 +
      digit(a >= a && !(b >= a)) * 100 + digit(a != b && !(a != a)) * 10 + digit(a.max(b) == 7 && a.min(b) == 5)

  /** `Char`: two are compared as the numbers they are. */
  def charOrder(): Int =
    val a = char('b')
    val b = char('a')
    digit(b < a && !(a < a)) * 100000 + digit(a <= a && !(a <= b)) * 10000 + digit(a > b && !(a > a)) * 1000 +
      digit(a >= a && !(b >= a)) * 100 + digit(a != b && !(a != a)) * 10 + digit(a == a && !(a == b))

  /** `Int` holds 32 bits: a sum and a product past them wrap, and a `Long` made of one does not. */
  def intWraps(): Int =
    val most = int(2147483647)
    val half = int(65536)
    digit(most + 1 < 0) * 100 + digit(half * half == 0) * 10 + digit(most.toLong + 1L > 0L)

  /** `Int`: a division by zero throws. */
  def intByZero(): Int =
    try int(1) / int(0)
    catch case _: ArithmeticException => 7

  /** `Long`: its arithmetic and order, and the `Int` of one that holds more than 32 bits. */
  def longs(): Int =
    val a = long(7L)
    val n = long(-7L)
    digit(a + n == 0L && a - n == 14L) * 10000 + digit(a * n == -49L) * 1000 +
      digit(n / 2L == -3L && n % 3L == -1L) * 100 + digit(n < a && a >= a && a != n) * 10 +
      digit(long(4294967297L).toInt == 1 && (-a) == n)

  /** `BigInt`: its arithmetic, cut towards zero as `Int`'s, and its order. */
  def bigs(): Int =
    val a = BigInt(int(7))
    val n = BigInt(long(-7L))
    digit(a + n == BigInt(0) && a - n == BigInt(14)) * 10000 + digit(a * n == BigInt(-49)) * 1000 +
      digit(n / BigInt(2) == BigInt(-3) && n % BigInt(3) == BigInt(-1)) * 100 +
      digit(n < a && a >= a && a != n && a > n && n <= n) * 10 + digit(-a == n)

  /** `BigInt`: a division by zero throws. */
  def bigByZero(): Int =
    try digit(BigInt(int(1)) / BigInt(int(0)) == BigInt(0))
    catch case _: ArithmeticException => 7

  /** `&&` and `||` take their right side only when the left does not decide; `!`, `==` and `!=`. */
  def truths(): Int =
    var asked = 0
    def yes(): Boolean = { asked = asked + 1; true }
    val both = int(1) == 2 && yes()
    val either = int(1) == 1 || yes()
    val each = int(1) == 1 && yes()
    digit(!both && either && each) * 1000 + digit(asked == 1) * 100 + digit(both != either) * 10 +
      digit(either == each)

  /** An option that holds a value. */
  def some(): Int =
    val o: Option[Int] = Some(int(3))
    var seen = 0
    o.foreach(x => seen = seen + x)
    digit(o.isDefined && o.nonEmpty && !o.isEmpty) * 100000 + digit(o.get == 3 && o.getOrElse(9) == 3) * 10000 +
      digit(o.map(x => x + 1) == Some(4)) * 1000 +
      digit(o.flatMap(x => if x > 5 then Some(x) else None).isEmpty) * 100 +
      digit(o.fold(0)(x => x * 2) == 6 && o.orElse(Some(9)) == Some(3)) * 10 + digit(o.toList == List(3) && seen == 3)

  /** An option that holds none. */
  def none(): Int =
    val o: Option[Int] = if int(1) == 2 then Some(3) else None
    val got = try o.get catch case _: NoSuchElementException => 7
    digit(!o.isDefined && !o.nonEmpty && o.isEmpty) * 10000 + digit(got == 7 && o.getOrElse(9) == 9) * 1000 +
      digit(o.map(x => x + 1).isEmpty && o.flatMap(x => Some(x)).isEmpty) * 100 +
      digit(o.fold(0)(x => x * 2) == 0 && o.orElse(Some(9)) == Some(9)) * 10 + digit(o.toList.isEmpty)

  /** An either, of each side. */
  def eithers(): Int =
    val r: Either[String, Int] = if int(1) == 1 then Right(3) else Left("no")
    val l: Either[String, Int] = if int(1) == 2 then Right(3) else Left("no")
    digit(r.isRight && !r.isLeft && l.isLeft && !l.isRight) * 10000 +
      digit(r.getOrElse(9) == 3 && l.getOrElse(9) == 9) * 1000 +
      digit(r.map(x => x + 1) == Right(4) && l.map(x => x + 1) == Left("no")) * 100 +
      digit(r.fold(_ => 0, x => x * 2) == 6 && l.fold(e => digit(e == "no"), x => x * 2) == 1) * 10 +
      digit(l.left.getOrElse("yes") == "no" && r.left.getOrElse("yes") == "yes")

  /** Tuples of two to five: their parts, each by its place, and their equality. */
  def tuples(): Int =
    val two = (int(1), int(2))
    val three = (int(1), int(2), int(3))
    val four = (int(1), int(2), int(3), int(4))
    val five = (int(1), int(2), int(3), int(4), int(5))
    digit(two._1 == 1 && two._2 == 2) * 10000 + digit(three._1 == 1 && three._3 == 3) * 1000 +
      digit(four._2 == 2 && four._4 == 4) * 100 + digit(five._1 == 1 && five._5 == 5 && five._3 == 3) * 10 +
      digit(two == (1, 2) && two != (2, 1) && five == (1, 2, 3, 4, 5))
