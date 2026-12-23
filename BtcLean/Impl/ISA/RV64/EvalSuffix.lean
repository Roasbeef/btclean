import BtcLean.Impl.ISA.RV64.EvalSuffixFinish
import BtcLean.Impl.ISA.RV64.EvalSuffixLoop
import BtcLean.Impl.ISA.RV64.EvalSuffixRead

/-!
  # RV64 EvalScript with a truncated push after a nonempty payload sequence

  Checked claims:
  * Up to 1,000 successful pushes reach the first failed token read.
  * The interpreter returns false and reports status 15. The stack
    contains exactly the independently decoded prefix, in script order.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence (Reached retainedCaller)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary data stop : Word} {r : Nat → Word} {m : Memory}
  {op : UInt8} {tail : List UInt8} {tokens : List Script.Token}

/-- With a malformed suffix the interpreter returns false through
its actual link. It installs the complete payloads in order and releases
the temporary reader after advancing over the failed token header. -/
theorem returns_suffix
    (setup : Sequence.Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (bad : ¬ Spend.Parses (op :: tail))
    (eq : Script.Token.readAll (op :: tail) = tokens)
    (bounds : ∀ tok ∈ tokens, 0 < tok.data.length ∧ tok.data.length ≤ 520)
    (pos : 1 ≤ tokens.length) (limit : tokens.length ≤ 1000)
    (status : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (runtime : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens)
    (cleanup : ∀ items array count buf cap t,
      Releases p (Sequence.retained live sp items array count) response
        (bias + coreRV64EvalScriptBase) sp buf cap t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array count items back,
      Run p live response bias fn sp ⟨base, r, m⟩ array count items back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Failed p live r sp array count items m) := by
  obtain _ | ⟨_, _⟩ := tokens
  · contradiction
  obtain ⟨items, array, count, buf, cap, last, _, _, _, reached, pc, prev, src, fail, order⟩ :=
    toFailure setup bad eq bounds limit runtime
  obtain ⟨t, read, location, no, opcode, state⟩ := failedRead setup prev pc src fail
  obtain ⟨back, via, before, out, trace, ret, step, result, _⟩ :=
    finish setup state location no status (cleanup items array count buf cap t)
  exact ⟨array, count, items, back,
    ⟨buf, cap, last, t, reached, pc, read, location, no, opcode, via⟩,
    order, before, out, trace, ret, step, result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
