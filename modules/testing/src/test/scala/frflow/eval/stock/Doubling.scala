package frflow.eval.stock

/** Code of another place than the classes that extend it are compiled into (these tests' classes, read from a
  * model of another module's tests): what a library a class calls into is.
  */
abstract class Doubling:
  /** Twice a count. */
  def doubled(count: BigInt): BigInt = count + count
