package frflow.core.analysis

/** What is stated of a definition from outside the code (`FrFlow/Code/Assumed.v`, `is_function`): called on
  * values read as `takes`, what it is called on first, it returns a value read as `gives` and changes nothing,
  * and what it returns is the function `is` of what it took. It is assumed, not proven.
  */
final case class OutsideFunction(member: OutsideFunction.Member, takes: List[OutsideFunction.Read],
    gives: OutsideFunction.Read, is: OutsideFunction.Is):
  /** The label a call of the definition is named by (`FrFlow/Code/Outside.v`, `label`). */
  def label: String = s"${member.owner} ${member.name} ${member.signature}"

object OutsideFunction:
  /** The definition, as the tree read from the code names it: what declares it, its name, its signature. */
  final case class Member(owner: String, name: String, signature: String)

  /** How a value the definition takes or returns is read as a typed value (`FrFlow/Code/Reading.v`): a number
    * of 32 bits or fewer, one of 64 bits, one of any size, a text, a truth value, nothing.
    */
  enum Read:
    case Int32, Int64, Number, Text, Truth, Nothing

  /** Which function of what it took the definition returns. */
  enum Is:
    /** Some function, named so. Nothing else is said of it. */
    case Named(function: String)

    /** The one value it took. */
    case Taken
