# Check the submission files against the original declarations in this repository.
# The optional Lean pass needs a prior build of Solution. Comparator checks the exports.
require "find"
require "json"
require "yaml"

Dir.chdir(File.expand_path("..", __dir__))
def check(ok, message)
  abort message unless ok
end

def unique_keys(node)
  if node.mapping?
    keys = node.children.each_slice(2).map { |k, _| k.value }
    check(keys.uniq == keys && !keys.include?("<<"), "Duplicate or merged YAML keys")
  end
  (node.children || []).each { |child| unique_keys(child) }
end

check([[], ["--lean"]].include?(ARGV), "Usage: ruby scripts/check-palomar.rb [--lean]")
count = 0
Find.find(".") do |p|
  Find.prune if %w[.lake .git].include?(File.basename(p))
  next unless p.end_with?(".lean")
  check(!File.symlink?(p), "Unexpected symlink #{p}")
  text = File.read(p)
  check(text.lines.size <= 10_000, "Too many lines in #{p}")
  check(text.match?(%r{\A(?:\s|--[^\n]*|/-.*?-/)*module\b}m), "Missing module header in #{p}")
  count += 1
end

cfg = JSON.parse(File.read("comparator.json"))
allowed = %w[propext Classical.choice Quot.sound]
check(cfg.values_at("challenge_module", "solution_module") == %w[Challenge Solution], "Wrong roots")
check(cfg.fetch("definition_names", []).empty?, "Definitions must be fully specified")
check(cfg.fetch("permitted_axioms").sort == allowed.sort, "Unexpected axiom list")
targets = cfg.fetch("theorem_names")
check(targets.size == 21 && targets.uniq == targets, "Expected 21 different theorems")
check(targets.first == "EndpointFN.Palomar.endpoint_family", "Missing principal theorem")

yaml = File.read("formalization.yaml")
unique_keys(YAML.parse_stream(yaml))
meta = YAML.safe_load(yaml)
check(meta["version"] == "v0.4" && yaml.bytesize <= 262_144, "Check metadata version and size")
project = meta.fetch("project")
%w[authors responsible_maintainers].each do |key|
  people = project.fetch(key)
  check(people.is_a?(Array) && people.any? && people.all? { |s| s.is_a?(String) && !s.strip.empty? },
        "Expected human names under #{key}")
end
check(project["license"] == "Apache-2.0" && File.file?("LICENSE"), "Check license")
check(meta.fetch("sources").any? { |s| s["id"] == "arXiv:2609.16326v1" && s["relationship"] == "formalizes" },
      "Missing manuscript citation")
status = meta.fetch("status")
check(status.fetch("axioms").sort == allowed.sort && status["sorry_count"] == 0 &&
      status["sorry_in_definitions"] == 0, "Check declared proof status")
main = status.fetch("main_results").first
check(main.values_at("declaration", "file", "comparator_config") == [targets.first, "Solution.lean", "comparator.json"],
      "Check main result")
mapping = meta.fetch("alignment").fetch("results")
check(mapping.map { |m| m["lean"] } == targets, "Metadata and comparator targets differ")

challenge = File.read("Challenge.lean")
solution = File.read("Solution.lean")
check(challenge.include?("namespace EndpointFN.Palomar\n"), "Wrong comparison namespace")
check(challenge.lines.size <= 1000 && challenge.bytesize <= 102_400, "Challenge too large")
imports = challenge.lines.grep(/\bimport\b/)
check(imports.any? && imports.all? { |l| l.match?(/^public import Mathlib(?:\.\w+)*$/) },
      "Challenge must import only Mathlib")
check(challenge.scan(/\bsorry\b/).size == targets.size, "Unexpected Challenge holes")

# Match this project's literal declaration format. Documentation can differ.
defs = {}
statements = {}
paths = Dir.glob("EndpointFN/Frozen/*.lean") +
  %w[Foundation/Viscosity Foundation/ZeroEquation Endpoint/Pointwise Endpoint/Localized Analysis/Radial].
    map { |file| "EndpointFN/#{file}.lean" }
paths.each do |path|
  src = File.read(path)
  ns = src[/^namespace ([\w.]+)$/, 1]
  if path.start_with?("EndpointFN/Frozen/")
    body = src[/^((?:@\[reducible\] )?def (\w+).*?)\nend EndpointFN$/m, 1]
    defs[body[/\bdef (\w+)/, 1]] = body if body
  end
  src.scan(/^(theorem (\w+) :\n.*?)(?= :=(?: by)?\n)/m) do |signature, name|
    statements["#{ns}.#{name}"] = signature
  end
end
check(defs.size == 24, "Expected 24 definitions")
defs.each { |name, body| check(challenge.include?(body + "\n"), "Changed definition #{name}") }
check(challenge.scan(/^(?:@\[reducible\] )?def (\w+)/).flatten.sort == defs.keys.sort,
      "Check definition names")
check(challenge.scan(/^theorem (\w+)/).flatten.sort == targets.map { |t| t.split(".").last }.sort,
      "Check theorem names")
expected = challenge.sub("\n\n/-!", "\nimport EndpointFN\n\n/-!")
mapping.each do |item|
  original = item.fetch("original")
  signature = statements.fetch(original)
  check(item["lean"] == "EndpointFN.Palomar.#{original.split('.').last}", "Changed proof mapping")
  hole = "#{signature} :=\n  by sorry\n"
  check(expected.include?(hole), "Missing or changed statement for #{original}")
  expected.sub!(hole) { "#{signature} :=\n  #{original}\n" }
end
check(solution == expected, "Solution must match Challenge and use the original proofs")
puts "Checked #{count} Lean files, 24 definitions, 21 statements and their proof references."

if ARGV == ["--lean"]
  probe = +"module\nimport all Solution\nimport EndpointFN\nimport Lean\n"
  defs.each_key { |d| probe << "example : @EndpointFN.Palomar.#{d} = @EndpointFN.#{d} := rfl\n" }
  probe << "open Lean in\nrun_cmd do\n  let env ← getEnv\n"
  probe << "  let allowed := #[#{allowed.map { |n| "``#{n}" }.join(', ')}]\n"
  probe << "  for n in #[#{targets.map { |n| "``#{n}" }.join(', ')}] do\n"
  probe << <<~'LEAN'.lines.map { |l| "    " + l }.join
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Expected theorem {n}"
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
  LEAN
  IO.popen(%w[lake env lean -DwarningAsError=true --stdin], "w") { |io| io.write(probe) }
  check($?.success?, "Lean checks failed")
  puts "Lean confirmed all 24 equalities and the axiom dependencies of all 21 proofs."
end
