import BtcLean.Impl.ISA.RV64.EvalNopData
import BtcLean.Impl.ISA.RV64.EvalReadAt

/-!
  # Repeated OP_NOP from the linked Core RV64 interpreter entry

  Induction on the prefix counts the completed iterations. The
  first token uses the entry proof. Each following call reads the
  next byte from the original script and reconstructs its end.

  Checked claims:
  * Up to 201 leading OP_NOPs can precede OP_0 or any byte above
    OP_PUSHDATA4 in a base script of at most 10000 bytes.
  * The position and operation count on return from that token
    read equal the prefix length.
  * The same caller frame and external memory invariant hold as
    after the first read.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m : Memory} {p : Permissions} {count : Nat} {op : UInt8} {bytes tail : List UInt8}

/-- After a legal prefix of OP_NOPs the linked reader returns the
next one-byte token, including its advanced cursor. Only the two
frames and the initial external writes can differ from entry. -/
theorem afterNops (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (shape : bytes = List.replicate count 97 ++ op :: tail)
    (limit : count ≤ 201) (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      DecodedAt base sp (data + word count) stop count count op r t ∧
      AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  induction count generalizing op tail with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at shape
    subst bytes
    rw [show data + word 0 = data from BitVec.add_zero _]
    exact firstToken prog small kind
  | succ n ih =>
    have prev : bytes = List.replicate n 97 ++ 97 :: op :: tail := by
      rw [shape, List.replicate_succ', List.append_assoc]
      rfl
    obtain ⟨t, run, decoded, frame, saved, exit⟩ := ih prev (by omega) (by decide)
    have suffix : bytes.drop (n + 1) = op :: tail := by
      rw [shape]
      exact List.drop_left' (by simp)
    have view := prog.view.drop (k := n + 1) (by simp [shape])
    rw [suffix] at view
    have add : data + word n + 1 = data + word (n + 1) := by
      rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
      rfl
    obtain ⟨u, loop, waiting, safe, out⟩ :=
      repeatNop env prog.ready.safe prog.write decoded frame exit (by omega) (by omega)
        (by rw [add]; exact view.live)
    rw [add] at waiting
    have prefixRun := run.trans loop
    obtain ⟨v, read, next, keep, final⟩ :=
      readAt prog apart readable prefixRun waiting safe out suffix kind
    exact ⟨v, prefixRun.trans read, next, keep, saved, final⟩

end BtcLean.Impl.ISA.RV64.Eval
