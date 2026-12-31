package frflow.project.rocq

/** Each member written as plain Scala (`clients.Models`) gives, on the JVM, what the member of Scala's library it
  * stands for gives.
  */
class ModelsSuite extends munit.FunSuite:
  private val lists: List[List[Int]] = List(Nil, List(7), List(1, 2, 3), List(3, 1, 2, 1), (1 to 40).toList)

  test("foldLeft: what the model folds is what `List.foldLeft` folds, in the same order") {
    lists.foreach { xs =>
      assertEquals(clients.Models.foldLeft(xs, 0, (sum: Int, x: Int) => sum * 10 + x),
        xs.foldLeft(0)((sum, x) => sum * 10 + x))
      assertEquals(clients.Models.foldLeft(xs, List.empty[Int], (seen: List[Int], x: Int) => x :: seen),
        xs.foldLeft(List.empty[Int])((seen, x) => x :: seen))
      assertEquals(clients.Models.foldLeft(xs, "", (text: String, x: Int) => text + x), xs.foldLeft("")(_ + _))
    }
  }

object ModelsSuite:
  /** The definitions the methods of `clients.Models` stand for, each by what declares it and its name, with the
    * method: its object's class and its name.
    */
  val stands: Map[(String, String), (String, String)] =
    Map(("scala.collection.LinearSeqOps", "foldLeft") -> ("frflow.project.rocq.clients.Models$", "foldLeft"))
