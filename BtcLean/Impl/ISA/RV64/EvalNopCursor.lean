import BtcLean.Impl.ISA.RV64.EvalNopData
import BtcLean.Impl.ISA.RV64.EvalReadAt

/-!
  # Reaching an arbitrary suffix in the RV64 interpreter

  The next reader call may see a data push, a truncated token or
  an ordinary instruction. All three start with the same live
  cursor, empty work vectors and disabled opcode mask.

  Checked claims:
  * After up to 201 OP_NOPs the next reader sees the original
    nonempty suffix with its script end and guard intact.
  * The operation count and position both equal the prefix length.
    The disabled opcode mask remains the value installed at entry.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m : Memory} {p : Permissions} {count : Nat} {op : UInt8} {bytes tail : List UInt8}

/-- The linked interpreter reaches the reader at the first byte after
a legal OP_NOP prefix. The remaining bytes are unrestricted. -/
theorem readerAfterNops (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (shape : bytes = List.replicate count 97 ++ op :: tail) (limit : count ≤ 201) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      Waiting base sp (data + word count) stop count count r t ∧
      readLE t.mem (sp + 64) 8 = enabledMask ∧ AfterRead r m t.mem sp ∧
      Reader p t.mem base sp guard (data + word count) (op :: tail).length ∧
      EndAt t.mem (r 11) stop ∧ ScriptRange t.mem (data + word count) stop (op :: tail) ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  induction count generalizing op tail with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at shape
    subst bytes
    rw [show data + word 0 = data from BitVec.add_zero _]
    obtain ⟨t, path, ⟨waiting, mask⟩, frame, ready⟩ := firstReader prog small
    exact ⟨t, path, waiting, mask, frame, ready⟩
  | succ n ih =>
    have prev : bytes = List.replicate n 97 ++ 97 :: op :: tail := by
      rw [shape, List.replicate_succ', List.append_assoc]
      rfl
    obtain ⟨t, run, waiting, mask, frame, reader, atEnd, view, saved, exit⟩ := ih prev (by omega)
    obtain ⟨u, read, decoded, keep, same, live⟩ :=
      readTokenKeeping waiting frame exit prog.write prog.size prog.ptr reader atEnd view
        (.inr (by decide))
    have suffix : bytes.drop (n + 1) = op :: tail := by
      rw [shape]
      exact List.drop_left' (by simp)
    have rest := prog.view.drop (k := n + 1) (by simp [shape])
    rw [suffix] at rest
    have add : data + word n + 1 = data + word (n + 1) := by
      rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
      rfl
    obtain ⟨v, loop, next, after, bits, out⟩ :=
      repeatNopKeeping env prog.ready.safe prog.write decoded keep live (by omega) (by omega)
        (by rw [add]; exact rest.live)
    rw [add] at next
    have path := (run.trans read).trans loop
    obtain ⟨ready, last, bytesAt⟩ := readerAt prog apart readable path after out suffix
    exact ⟨v, path, next, bits.trans (same.trans mask), after, ready, last, bytesAt, saved, out⟩

end BtcLean.Impl.ISA.RV64.Eval
