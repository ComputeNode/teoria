package frflow.dsl.compiled.source

import frflow.core.code.{Datum, ReadUnit}
import java.nio.file.Paths

/** Code read for a model that speaks of its execution: the TASTy files of the place a class was compiled into,
  * each named by its path there (`ox/internal/ThreadHerd.tasty` is `ox_internal_ThreadHerd`).
  */
object ReadCode:
  /** The file a class was compiled into: its own, or that of the class it is written inside. Definitions written
    * outside any class are in the file of their source file's object (`ox/fork$package.tasty`).
    */
  def of(cls: Class[?]): List[ReadUnit] =
    val file = fileOf(cls.getName)
    of(cls, _ == file)

  private def fileOf(name: String): String =
    val top = if name.contains("$package") then name.take(name.indexOf("$package") + "$package".length)
      else name.takeWhile(_ != '$')
    top.replace('.', '/') + ".tasty"

  /** The file of the first class and, however far, those of the classes its code names that are in its place or
    * in the place of one of the other classes given, but the classes `left`: what a call of a method of the
    * class may run.
    */
  def reaching(from: List[Class[?]], left: Set[String]): List[ReadUnit] = from match
    case Nil      => Nil
    case cls :: _ =>
      val skipped = left.map(fileOf)
      val roots = from.flatMap(rootOf).distinct
      def within(path: String): String = roots.find(path.startsWith).fold(path)(r => path.drop(r.length))
        .dropWhile(_ == '/')
      def named(tree: Datum): Set[String] = ReadClasses.mentioned(tree).map(fileOf).toSet -- skipped
      ReadSource.reaching(from, p => within(p) == fileOf(cls.getName))(tree =>
        val files = named(tree)
        p => files(within(p))).map((path, tree) => unit(within(path), tree, cls.getClassLoader))

  /** The files whose paths, from the root of the classes, `keep` takes. */
  def of(cls: Class[?], keep: String => Boolean): List[ReadUnit] =
    val root = rootOf(cls)
    ReadSource.only(cls, p => keep(relative(root, p))).collect { case (path, tree) if keep(relative(root, path)) =>
      unit(relative(root, path), tree, cls.getClassLoader) }

  /** Where a class was compiled into: the root its files' paths are from. */
  private def rootOf(cls: Class[?]): Option[String] =
    Option(cls.getProtectionDomain.getCodeSource).map(s => Paths.get(s.getLocation.toURI).toString)

  private def relative(root: Option[String], path: String): String =
    root.filter(path.startsWith).fold(path)(r => path.drop(r.length)).dropWhile(_ == '/')

  private def unit(file: String, tree: Datum, loader: ClassLoader): ReadUnit =
    ReadUnit(file.stripSuffix(".tasty").replaceAll("[^A-Za-z0-9]", "_"), tree, ReadClasses.of(tree, loader))
