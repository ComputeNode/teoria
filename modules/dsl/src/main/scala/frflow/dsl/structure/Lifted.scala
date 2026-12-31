package frflow.dsl.structure

/** A class named to be read from the TASTy the compiler wrote for it (`lifted[RecordedLimits]`): what a
  * structure's word is defined by (`limits.define(lifted[RecordedLimits])`), and the code a model's execution is
  * of (`history.executing(lifted[Latch])`). `words` is the word of each structure the class holds, in the order
  * its constructor takes them. `beside` names, each by one of its classes, the other places whose code is read
  * with the class's: a library the class calls into (`lifted[Totals].withCodeOf[Units.type]`). Nothing is read
  * where it is written: the class is read as the model is built.
  */
final class Lifted[C] private[dsl] (val cls: Class[?], val words: List[StructureDeclaration[?]],
    val beside: List[Class[?]]):
  /** The same class, read with the code of the place `D` was compiled into (a directory of classes, a jar): a
    * call from the class into that place runs the code read there, and is no call outside the code.
    */
  def withCodeOf[D](using d: scala.reflect.ClassTag[D]): Lifted[C] = Lifted[C](cls, words, beside :+ d.runtimeClass)
