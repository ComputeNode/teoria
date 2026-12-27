ThisBuild / scalaVersion := "3.10.0"
ThisBuild / scalacOptions ++= Seq("-deprecation", "-feature", "-Werror", "-language:implicitConversions")

// Library versions, shared by every module.
val circe = "io.circe" %% "circe-core" % "0.14.17"
val circeParser = "io.circe" %% "circe-parser" % "0.14.17"
val cats = "org.typelevel" %% "cats-core" % "2.13.0"
val catsEffect = "org.typelevel" %% "cats-effect" % "3.6.3"
val fs2 = Seq("co.fs2" %% "fs2-core" % "3.12.2", "co.fs2" %% "fs2-io" % "3.12.2")
val decline = "com.monovore" %% "decline" % "2.5.0"
val http4s = Seq("http4s-ember-server", "http4s-dsl", "http4s-circe").map("org.http4s" %% _ % "0.23.33") :+
  // Ember logs through SLF4J and warns on start without a binding. The routes handle their own failures, so its log is discarded.
  "org.slf4j" % "slf4j-nop" % "1.7.36"
val munit = "org.scalameta" %% "munit" % "1.1.1" % Test
val munitEffect = "org.typelevel" %% "munit-cats-effect" % "2.1.0" % Test
val catsEffectTestkit = "org.typelevel" %% "cats-effect-testkit" % "3.6.3" % Test
val lawTests = Seq("org.typelevel" %% "cats-kernel-laws" % "2.13.0" % Test,
  "org.typelevel" %% "discipline-munit" % "2.0.0" % Test)

// Tests tagged `Rocq` run a live interpreter (the disk, git, Rocq end to end: minutes): plain `sbt test` leaves them
// out, `sbt rocqTest` runs them, `sbt testAll` runs both.
lazy val RocqTest = config("rocq").extend(Test)
val withoutRocq = Tests.Argument(TestFrameworks.MUnit, "--exclude-tags=Rocq")
def rocqTagged: Seq[Setting[?]] =
  inConfig(RocqTest)(Defaults.testTasks) ++ Seq(
    Test / testOptions += withoutRocq,
    RocqTest / testOptions := (RocqTest / testOptions).value.filterNot(_ == withoutRocq) :+
      Tests.Argument(TestFrameworks.MUnit, "--include-tags=Rocq"))
addCommandAlias("rocqTest", "Rocq/test")
addCommandAlias("testAll", "; test; Rocq/test")
// A new project: `sbt "frflowInit toy --as NAME"` (an empty FrModel and its line below; `--as` lists you as the first
// decider); with an AI agent's layer on top, `sbt "frflowInitAgent toy --as NAME"`.
addCommandAlias("frflowInit", "cli/runMain frflow.cli.Init")
addCommandAlias("frflowInitAgent", "agent/runMain frflow.agent.Init")

// The modules: each `module(name, libraries*)` under modules/<name>/, sbt id `<name>` (but `evaluation`, below),
// package `frflow.<name>`, its warnings errors. The module graph is written here only.
val strict = Seq("-Wunused:all", "-Wnonunit-statement", "-Wvalue-discard")
def module(name: String, libraries: ModuleID*) = Project(name, file(s"modules/$name"))
  .configs(RocqTest).settings(rocqTagged)
  .settings(Keys.name := s"frflow-$name", libraryDependencies ++= munit +: inspector +: libraries,
    scalacOptions ++= strict,
    // The tests read the examples, whose classes are checked for capture and separation: experimental in Scala.
    Test / scalacOptions += "-experimental")

// What reads a compiled class's TASTy as a model is built (`dsl.compiled.Inspect`). sbt does not pass a Scala
// compiler artifact on from a project to those that depend on it, so every project names it.
val inspector = "org.scala-lang" %% "scala3-tasty-inspector" % "3.10.0"

lazy val root = project.in(file("."))
  .aggregate(core, dsl, proof, eval, executions, testing, decision, wire, shell, api, cli, web, agent,
    linksModel, links, paymentsModel, payments, oxModel, ox, oxProbe)
  .configs(RocqTest).settings(rocqTagged)
  .settings(publish / skip := true)

/** Names, types, the term algebras and core interpreters, the IR, statements, validation, checking, consistency. */
lazy val core = module("core", cats).settings(libraryDependencies ++= lawTests)

/** The DSL a model is written in: terms, nodes, structures, models, the compiler of classes; its elaboration. */
lazy val dsl = module("dsl", cats).dependsOn(core)

/** Obligations, the generated AST and its printers, lowering, layout, reading Rocq's report, the judges. */
lazy val proof = module("proof", cats).dependsOn(core % "compile->compile;test->test")

/** The Scala meaning of terms: the evaluator, examples, the values a call reads; the facade
  * `frflow.*` FrFlow's examples are written in. Its tests read core's generated terms and proof's printer. Its sbt
  * id is `evaluation`: `eval` is sbt's own command, so `sbt eval/test` would evaluate `/test` as Scala.
  */
lazy val eval = module("eval", cats)
  .withId("evaluation")
  .dependsOn(dsl, proof % "test->test")

/** What a statement about code that takes time is written with: the values of the code, the events of an execution
  * (the calls made and completed at its moments, and who makes them), and real code read as the call it is.
  * Written in FrFlow's own DSL: its types, words and definitions are a model's like any other. Its tests prove
  * models over it in Rocq (the shell's test harness).
  */
lazy val executions = module("executions", cats).dependsOn(eval, shell % "test->test")

/** Generators and what draws them, the searches for witnesses and refutations, and the examples' runner (an sbt
  * test framework, so `sbt test` runs a project's `FrFlowExamples`). Its tests read FrFlow's examples
  * (examples/<name>).
  */
lazy val testing = module("testing", cats, "org.scala-sbt" % "test-interface" % "1.0")
  .settings(libraryDependencies ++= lawTests :+ "org.typelevel" %% "cats-laws" % "2.13.0" % Test,
    testFrameworks += TestFramework("frflow.testing.examples.ExamplesFramework"))
  .dependsOn(eval % "compile->compile;test->test", linksModel % "test->test",
    paymentsModel % "test->test")

/** The developer's decisions: content, the ledger, the deciders, review, the rules of each command. */
lazy val decision = module("decision", cats).dependsOn(core)

/** The files FrFlow writes under a project's .frflow/ (the ledger, the deciders' list, checks) and the snapshot
  * the front ends read: rows of its own, and explicit codecs, each file with its version. Only the shell depends on it.
  */
lazy val wire = module("wire", cats, circe, circeParser)
  .settings(libraryDependencies += "org.scalameta" %% "munit-scalacheck" % "1.0.0" % Test)
  .dependsOn(proof, decision, eval)

/** The imperative shell (sbt id `project`, package `frflow.project`; `project` itself names sbt's own method here): the
  * algebras of the project's files, Rocq, git, the keys and the ledger's store, each with its live and in-memory
  * interpreters; the analysis of a project (contents, fingerprints, standings), and the programs (check, status,
  * decide, export) over them. Its tests read FrFlow's examples (examples/<name>).
  */
lazy val shell = module("project", (Seq(cats, catsEffect, munitEffect, catsEffectTestkit) ++ fs2)*)
  .dependsOn(proof, testing % "compile->compile;test->test", decision, wire)
  // Its Rocq tests read Ox's TASTy from its jar (`rocq.OxSourceSuite`, `rocq.OxRunSuite`), and scodec-bits'
  // (`rocq.ScodecSuite`).
  .settings(libraryDependencies ++= Seq("com.softwaremill.ox" %% "core" % "1.1.0" % Test,
    "org.scodec" %% "scodec-bits" % "1.2.4" % Test))

/** The API front ends call: three algebras (`Reading`, `Deciding`, `Proving`) over a project, the views they return
  * (`api.view`, `api.node`: front ends see nothing else), and the live and in-memory interpreters. Its tests read the
  * shell's projects in memory.
  */
lazy val api = module("api", (Seq(cats, catsEffect, munitEffect) ++ fs2)*)
  .settings(libraryDependencies ++= lawTests)
  .dependsOn(shell % "compile->compile;test->test")

/** The command line a project's main object extends (`FrFlowApp`, the composition root): its commands, colors, the
  * interactive review, and `init`; layers on top add their commands (`CliExtension`). Its tests read the API's.
  */
lazy val cli = module("cli", cats, catsEffect, decline, munitEffect)
  .settings(forkedAtRoot)
  .dependsOn(api % "compile->compile;test->test")

/** `init` runs forked from the build's directory (`frflowInit`), so it exits with its own code. */
def forkedAtRoot: Seq[Setting[?]] = Seq(run / fork := true, run / baseDirectory := (ThisBuild / baseDirectory).value)

/** The web view (`serve`): the page, and routes onto the API, over http4s on localhost; layers on top add routes and
  * a script (`WebExtension`). The CLI does not depend on it.
  */
lazy val web = module("web", (Seq(catsEffect, circe, munitEffect) ++ http4s)*)
  .dependsOn(api % "compile->compile;test->test")

/** A layer on top for an AI agent building the system: the conversation a project starts from, the developer's
  * requests and the agent's answers, its queue, `context`, their commands and web panels. It proposes and asks;
  * deciding stays the developer's.
  */
lazy val agent = module("agent",
    (Seq(cats, catsEffect, circe, circeParser, decline, munitEffect) ++ http4s)*)
  .settings(forkedAtRoot)
  .dependsOn(cli % "compile->compile;test->test", web % "compile->compile;test->test")

/** The java command that runs a project's CLI on a terminal (colors, the interactive review): what `bin/frflow` runs. */
val cliLauncher = taskKey[File]("Writes the java command running this project's CLI, for bin/frflow")
val serve = inputKey[Unit]("The project's web view on localhost, until stopped: serve [--port N] [--as NAME]")

/** A project, as `init` writes its line (`frflow.cli.Init`), under examples/<name>/: its main object runs the CLI with
  * its examples' classes on the classpath (`frflow.tests` names where they are), `cliLauncher` writes that java command
  * for `bin/frflow`, and `serve` runs its web view; `layers`, the layers on top it uses (the AI agent's by default).
  */
def example(name: String, layers: Seq[ClasspathDep[ProjectReference]] = Seq(agent)) =
  commandLine(Project(name, file(s"examples/$name")), layers, Def.setting((Test / classDirectory).value))

/** One of FrFlow's own examples, in two projects, so that FrFlow's suites can test it with no cycle in the build: its
  * model (sbt id `<name>Model`, under examples/<name>: its statements and code in src/main, its examples in src/test,
  * its proofs in rocq/Proofs), which testing's tests depend on; and its command line (`<name>`, under
  * examples/<name>/app: its main object alone), made as `example` makes one, over the model.
  */
def exampleModel(name: String) = Project(s"${name}Model", file(s"examples/$name"))
  .configs(RocqTest).settings(rocqTagged)
  .settings(Keys.name := s"frflow-example-$name", scalacOptions ++= strict, publish / skip := true,
    libraryDependencies ++= Seq(munit, inspector))
  .dependsOn(eval)

def exampleApp(name: String, model: Project, layers: Seq[ClasspathDep[ProjectReference]] = Seq(agent)) =
  commandLine(Project(name, file(s"examples/$name/app")), layers, Def.setting((model / Test / classDirectory).value))
    .dependsOn(model % "compile->compile;test->test")
    .settings(Compile / run / mainClass := Some(s"$name.${name}Cli"))

def commandLine(p: Project, layers: Seq[ClasspathDep[ProjectReference]], tests: Def.Initialize[File]) = p
  .dependsOn((Seq[ClasspathDep[ProjectReference]](cli, web) ++ layers)*)
  .configs(RocqTest).settings(rocqTagged)
  .settings(
    libraryDependencies ++= Seq(munit, inspector), publish / skip := true, run / fork := true, Test / fork := true,
    run / javaOptions ++= Seq("-Dstdout.encoding=UTF-8", "-Dstderr.encoding=UTF-8", "-Dfile.encoding=UTF-8"),
    run / javaOptions += "-Dfrflow.tests=" + tests.value.getAbsolutePath,
    Compile / run := Defaults.runTask(Test / fullClasspath, Compile / run / mainClass, Compile / run / runner)
      .evaluated,
    Compile / runMain := Defaults.runMainTask(Test / fullClasspath, Compile / run / runner).evaluated,
    run / baseDirectory := (ThisBuild / baseDirectory).value,
    Test / baseDirectory := (ThisBuild / baseDirectory).value,
    cliLauncher := {
      val launch = target.value / "frflow.launch"
      val main = (Compile / run / mainClass).value.getOrElse(sys.error(s"${Keys.name.value} has no main class"))
      val classpath = (Test / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
      IO.writeLines(launch, (run / javaOptions).value ++ Seq("-cp", classpath, main))
      launch
    },
    serve := Def.inputTaskDyn {
      val args = complete.DefaultParsers.spaceDelimited("[--port N] [--as NAME]").parsed
      val main = (Compile / run / mainClass).value.getOrElse(sys.error(s"${Keys.name.value} has no main class"))
      (Compile / runMain).toTask((Seq("frflow.web.Serve", main) ++ args).mkString(" ", " ", ""))
    }.evaluated)

/** What capture and separation checking need of the compiler: they are experimental. */
val checked = Seq(scalacOptions += "-experimental")

/** A link shortener: three members, `shorten`, `resolve` and `remove`, with claims on each and on how they relate;
  * its class is read from its TASTy and proven to meet them.
  */
lazy val linksModel = exampleModel("links").settings(checked)
lazy val links = exampleApp("links", linksModel, layers = Nil).settings(checked)

/** A payment stream: a handler of card payments from a log, over card limits, a ledger and the consumer's offsets.
  * Proven to apply each payment once through redelivery, a crash at any step, and two instances at once. Its classes
  * are read from their TASTy as the model is built, so the compiler keeps nothing for it; what capture and
  * separation checking need is marked experimental.
  */
lazy val paymentsModel = exampleModel("payments").settings(checked)
lazy val payments = exampleApp("payments", paymentsModel, layers = Nil).settings(checked)

val oxCore = "com.softwaremill.ox" %% "core" % "1.1.0"

/** Ox's threads: what holds of a scope's herd once `unsupervised` or `supervised` has completed, stated over the
  * executions of Ox's own code, read from its jar (`examples/ox/README.md`).
  */
lazy val oxModel = exampleModel("ox").dependsOn(executions % "compile->compile;test->test")
  // The model of Ox's threads speaks of Ox's own classes, read from this jar.
  .settings(libraryDependencies += oxCore)
// The command line names the model, whose statements name Ox's classes: it has the jar too.
lazy val ox = exampleApp("ox", oxModel, layers = Nil).settings(libraryDependencies += oxCore)

/** Programs that run Ox 1.1.0 to see what the model's statements about it predict (`examples/ox/probe`): compiled
  * with the build, and each run by hand, as its file says (`sbt "oxProbe/runMain IsEmptyProbe 30 2"`).
  */
lazy val oxProbe = Project("oxProbe", file("examples/ox/probe"))
  .settings(libraryDependencies += oxCore, fork := true, publish / skip := true)
