{-# LANGUAGE ApplicativeDo #-}

module Aegle.Cli (main) where

import Aegle.Cli.Add qualified as Add
import Aegle.Cli.Analogues qualified as Analogues
import Aegle.Cli.Repeats qualified as Repeats
import Aegle.Cli.Apply qualified as Apply
import Aegle.Cli.Export qualified as Export
import Aegle.Cli.Find qualified as Find
import Aegle.Cli.Import qualified as Import
import Aegle.Cli.Index qualified as Index
import Aegle.Cli.Interactive qualified as Interactive
import Aegle.Cli.Laws qualified as Laws
import Aegle.Cli.Outline qualified as Outline
import Aegle.Cli.Search qualified as Search
import Aegle.Cli.Serve qualified as Serve
import Aegle.Cli.Shapes qualified as Shapes
import Aegle.Prelude hiding (reader)
import Data.Text qualified as T
import Hasql.Connection.Setting
import Hasql.Connection.Setting.Connection qualified as ConnSetting
import Hasql.Connection.Setting.Connection.Param
import Hasql.Pool.Config qualified as Pool
import OptEnvConf hiding (Command)
import Paths_aegle_app

--------------------------------------------------------------------------------
-- Options

data Command
  = Index Index.Command
  | Add Add.Command
  | CheckConfig FilePath
  | Status Hasql.Connection.Setting.Setting
  | Search Search.Command
  | Find Search.Command
  | Lookup Search.Lookup
  | Import Import.Command
  | Outline Outline.Command
  | Analogues Analogues.Command
  | Repeats Repeats.Command
  | Shapes Shapes.Command
  | Laws Laws.Command
  | Apply Apply.Command
  | Deps Search.Lookup
  | Uses Search.Lookup
  | Interactive Interactive.Command
  | Serve Serve.Command
  | Export Export.Command

instance HasParser Command where
  settingsParser =
    commands
      [ index,
        addCommand,
        command "check-config" "Check library dependencies and module collisions without PostgreSQL"
          (CheckConfig <$> argSetting "CONFIG_FILE" "YAML library configuration" str),
        command "status" "Inspect index coverage without migrating or indexing" (Status <$> connectionSetting),
        search,
        find,
        lookupCommand,
        importCommand,
        outline,
        analogues,
        repeatsCommand,
        shapesCommand,
        lawsCommand,
        apply,
        command "deps" "List the constants that the statement of a declaration mentions" (Deps <$> nameQuery),
        command "uses" "List the declarations whose statement mentions a constant" (Uses <$> nameQuery),
        interactive,
        serve,
        export
      ]
    where
      index = command "index" "Index Agda libraries" do
        connSetting <- connectionSetting
        configFile <- argSetting "CONFIG_FILE" "YAML file listing Agda libraries to index" str
        enableStatistics <- longSwitchSetting "statistics" "Collect statistics"
        heartbeat <- longSetting "heartbeat" "SECONDS" "Interval of progress and memory reports (0 disables them)" auto 30
        definitionTimeout <-
          optional $
            setting
              [ option,
                long "definition-timeout",
                reader auto,
                metavar "SECONDS",
                help "Retranslate a definition with all definitions opaque if its translation takes longer"
              ]
        moduleTimeout <-
          optional $
            setting
              [ option,
                long "module-timeout",
                reader auto,
                metavar "SECONDS",
                help "Give up on a module after this time, record it and continue"
              ]
        interfaceOnly <- longSwitchSetting "interface-only" "Read up-to-date .agdai files only, never type-check, and report the modules without one"
        fresh <- longSwitchSetting "fresh" "Discard all existing index data and start over"
        resume <- longSwitchSetting "resume" "Keep modules indexed by an earlier, possibly interrupted, run with the same settings, and index only the remaining or changed ones"
        logDefinitionTimes <- longSwitchSetting "log-definition-times" "Write the translation time of every definition to .aegle-log/definitions.log"
        pure $ Index Index.Command {..}

      addCommand = command "add" "Add files that Agda has checked to the index, without indexing anything else" do
        connSetting <- connectionSetting
        files <- some $ argSetting "FILE" "For example: src/Foo.agda" str
        pure $ Add Add.Command {..}

      search = command "search" "Search within indexed library" do
        connSetting <- connectionSetting
        query <- argSetting "QUERY" "Type expression to search for" str
        timeout <- longSetting "timeout" "TIMEOUT" "Search timeout in μs" auto 10000000
        output <- outputSettings
        pure $ Search Search.Command {..}

      find = command "find" "Find declarations by the shape of their statement, written as in Agda source" do
        connSetting <- connectionSetting
        query <- argSetting "PATTERN" "For example: x ≤ y → y ≤ x → x ≡ y" str
        timeout <- longSetting "timeout" "TIMEOUT" "Search timeout in μs" auto 30000000
        output <- outputSettings
        pure $ Find Search.Command {..}

      lookupCommand = command "lookup" "Look up a declaration or re-export by its name, qualified or not" (Lookup <$> nameQuery)

      importCommand = command "import" "Suggest the import for names that are not in scope; without a NAME, read Agda's messages from the standard input" do
        connSetting <- connectionSetting
        names <- many $ argSetting "NAME" "For example: cong₂, ∷, Q.nonNegative" str
        file <- optional $ setting [option, long "file", reader str, metavar "FILE", help "The Agda file that needs the names"]
        pure $ Import Import.Command {..}

      outline = command "outline" "List the declarations of a module as written, without a database" do
        target <- argSetting "MODULE_OR_FILE" "For example: Data.Rational.Properties or src/Foo.agda" str
        words <- many $ argSetting "WORD" "Show only names that contain one of these words" str
        pure $ Outline Outline.Command {..}

      analogues = command "analogues" "Find modules that develop the same theory for other operations, and lemmas that one of them may lack" do
        connSetting <- connectionSetting
        target <- optional $ argSetting "MODULE" "For example: Algebra.RationalUltrametric; without it, the best pairs of all modules" str
        output <- outputSettings
        pure $ Analogues Analogues.Command {..}

      repeatsCommand = command "repeats" "Groups of lemmas with equal statements up to renaming, as JSON; tools/repeated-lemmas ranks them" do
        connSetting <- connectionSetting
        minSize <- fromMaybe 12 <$> optional (argSetting "SIZE" "Leave out smaller statements; default 12" auto)
        pure $ Repeats Repeats.Command {..}

      shapesCommand = command "shapes" "Recognise the laws of an operation: homomorphism, unit, map composition, exchange of sums; without a MODULE, operations that have the laws of a fold" do
        connSetting <- connectionSetting
        target <- optional $ argSetting "MODULE" "For example: Algebra.RangeSum" str
        law <- optional $ setting [option, long "law", reader str, metavar "LAW", help "Only this law, for example exchange, or all"]
        output <- outputSettings
        pure $ Shapes Shapes.Command {..}

      lawsCommand = command "laws" "Find lemmas that are instances of the laws in a library of shapes, as JSON lines; tools/find-shapes ranks them" do
        connSetting <- connectionSetting
        patterns <- fromMaybe "agda-refactor-shapes" <$> optional (setting [option, long "shapes", reader str, metavar "LIBRARY", help "The library of shapes; default agda-refactor-shapes"])
        shape <- optional (setting [option, long "shape", reader str, metavar "NAME", help "Only shapes with NAME in their names"])
        part <- (,) <$> setting [option, long "part", reader auto, metavar "K", value 0, help "With --parts N: only every N-th law, from number K"] <*> setting [option, long "parts", reader auto, metavar "N", value 1, help "Divide the laws among N processes"]
        libraries <- many $ argSetting "LIBRARY" "Look only in this library, for example agda-number-theory" str
        pure $ Laws Laws.Command {..}

      apply = command "apply" "Find lemmas that prove a goal, and the premises that remain; without a GOAL, what follows from the assumptions" do
        connSetting <- connectionSetting
        goal <- optional $ argSetting "GOAL" "For example: x * z ≤ y * z" str
        assumptions <- many $ setting [option, long "have", reader str, metavar "TYPE", help "An assumption, for example: x ≤ y"]
        about <- many $ setting [option, long "about", reader str, metavar "NAME", help "Only lemmas whose statement mentions this name, for example: ℚ"]
        output <- outputSettings
        pure $ Apply Apply.Command {..}

      nameQuery = do
        connSetting <- connectionSetting
        qualifiedName <- argSetting "MODULE.NAME" "Exact qualified name" str
        output <- outputSettings
        pure Search.Lookup {..}

      outputSettings = do
        json <- longSwitchSetting "json" "Print compact JSON (default limit 10)"
        limit <- optional $ setting [option, long "limit", reader auto, metavar "N", help "Maximum results to display"]
        library <- optional $ setting [option, long "library", reader str, metavar "LIBRARY", help "Exact defining library name"]
        pure Search.Output {..}

      interactive = command "interactive" "Interactive search shell" do
        connSetting <- connectionSetting
        pure $ Interactive Interactive.Command {..}

      export = command "export" "Print indexed declarations as JSON lines" do
        connSetting <- connectionSetting
        pure $ Export Export.Command {..}

      serve = command "serve" "Run web server" do
        poolConfig <- poolConfig
        port <- envSetting "PORT" "HTTP port to listen on" auto
        timeout <- longSetting "timeout" "TIMEOUT" "Search timeout in μs" auto 1000000
        agdaHtmlDir <- longSetting "html-dir" "HTML_DIR" "Directory containing generated Agda HTML files" str "html"
        pure $ Serve Serve.Command {..}

      connectionSetting =
        asum
          [ envSetting "DATABASE_URL" "PostgreSQL connection URI" do
              connection . ConnSetting.string . T.pack <$> str,
            do
              host <- envSetting "DATABASE_HOST" "PostgreSQL host" do
                host . T.pack <$> str
              port <- envSetting "DATABASE_PORT" "PostgreSQL port" do
                port <$> auto
              user <- envSetting "DATABASE_USER" "PostgreSQL user" do
                user . T.pack <$> str
              password <- envSetting "DATABASE_PASSWORD" "PostgreSQL password" do
                password . T.pack <$> str
              database <- envSetting "DATABASE_NAME" "PostgreSQL database name" do
                dbname . T.pack <$> str
              pure $ connection $ ConnSetting.params [host, port, user, password, database]
          ]

      poolConfig = do
        connSetting <- connectionSetting
        pure $ Pool.settings [Pool.staticConnectionSettings [connSetting]]

      argSetting var helpText readf =
        setting [argument, reader readf, metavar var, help helpText]

      longSetting opt var helpText readf def =
        setting [option, long opt, reader readf, metavar var, help helpText, value def]

      envSetting var helpText readf =
        setting [env var, metavar var, reader readf, help helpText]

      longSwitchSetting opt helpText =
        setting [switch True, value False, long opt, help helpText]

--------------------------------------------------------------------------------

main :: IO ()
main = do
  cmd <- runSettingsParser version "Type-based library search for Agda"
  case cmd of
    Index cmd -> Index.index cmd
    Add cmd -> Add.add cmd
    CheckConfig file -> Index.checkConfig file
    Status conn -> Index.status conn
    Search cmd -> Search.search cmd
    Find cmd -> Find.find cmd
    Lookup cmd -> Search.lookupDeclaration cmd
    Import cmd -> Import.importNames cmd
    Outline cmd -> Outline.outline cmd
    Apply cmd -> Apply.apply cmd
    Analogues cmd -> Analogues.analogues cmd
    Repeats cmd -> Repeats.repeats cmd
    Shapes cmd -> Shapes.shapes cmd
    Laws cmd -> Laws.laws cmd
    Deps cmd -> Search.dependencies cmd
    Uses cmd -> Search.uses cmd
    Interactive cmd -> Interactive.interactive cmd
    Serve cmd -> Serve.serve cmd
    Export cmd -> Export.export cmd
