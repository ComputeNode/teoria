package frflow.project.rocq

import clients.{Collections, Values}

/** The programs that test what Rocq says the members of Scala's library mean (`FrFlow/Scala/Library*.v`): one
  * for each kind of value and collection, each asking the members the library gives a meaning to. They are run
  * as the programs written against Ox are (`OxClients`, `OxRunSuite`).
  */
object OxLibraryClients:
  private val values = OxClients.of(Values)(
    "intSums" -> Values.intSums,
    "intDivision" -> Values.intDivision,
    "intOrder" -> Values.intOrder,
    "charOrder" -> Values.charOrder,
    "intWraps" -> Values.intWraps,
    "intByZero" -> Values.intByZero,
    "longs" -> Values.longs,
    "bigs" -> Values.bigs,
    "bigByZero" -> Values.bigByZero,
    "truths" -> Values.truths,
    "some" -> Values.some,
    "none" -> Values.none,
    "eithers" -> Values.eithers,
    "tuples" -> Values.tuples)

  private val collections = OxClients.of(Collections)(
    "listBuilt" -> Collections.listBuilt,
    "listAsked" -> Collections.listAsked,
    "listMissing" -> Collections.listMissing,
    "listThrough" -> Collections.listThrough,
    "listAs" -> Collections.listAs,
    "vectors" -> Collections.vectors,
    "sets" -> Collections.sets,
    "maps" -> Collections.maps)

  val all: List[OxClients.Program] = values ++ collections
