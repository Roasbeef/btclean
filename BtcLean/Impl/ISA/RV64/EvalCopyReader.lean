import BtcLean.Impl.ISA.RV64.EvalCopySuffix

/-!
  # An RV64 token read after OP_0

  The locking script is stored inline or indirectly. Its header and
  bytes must still be those at entry after the helper allocation.

  Checked claims:
  * At suffix index k, the linked reader sees the original byte after
    the first k suffix bytes. A NOP there advances the cursor while
    leaving the position, count and saved state intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State} {n : Nat}

/-- After the allocation, the first OP_0 accounts for one position
and no operations. Reading a NOP at suffix index k leaves the position
at k + 1 and the count at k until the handler runs. -/
theorem Suffix.read {tail rest : List UInt8} {k : Nat}
    (extra : Suffix p live m r base sp data (0 :: tail).length)
    (prog : Program p m base sp guard canary r data stop (0 :: tail))
    (prior : CopiedReads live r sp m heap)
    (start : AfterRead r heap heap sp)
    (run : ViaCopy p live response base sp fresh ⟨base, r, m⟩ t)
    (waiting : Waiting base sp (data + word (k + 1)) stop (k + 1) k r t)
    (frame : AfterRead r heap t.mem sp) (exit : ExitFrame p saved t.mem base sp guard canary r)
    (shape : tail.drop k = 97 :: rest) :
    CheckedArrives p t (fun u =>
      DecodedAt base sp (data + word (k + 1)) stop (k + 1) k 97 r u ∧
      AfterRead r heap u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  have now : CopiedReads live r sp m t.mem := by
    intro a j span low high obj
    rw [frame a j low high, ← start a j low high]
    exact prior a j span low high obj
  have parse : Script.Token.read 0 tail = some (⟨0, []⟩, tail) := by rfl
  obtain ⟨last, bytes⟩ := now.suffix prog extra.object.1 extra.object.2.1 extra.object.2.2
    extra.script.1 extra.script.2.2 parse
  have len := congrArg List.length shape
  rw [List.length_drop, List.length_cons] at len
  have fit : k + 1 + (97 :: rest).length ≤ (0 :: tail).length := by
    simp only [List.length_cons]
    omega
  have view := bytes.drop (k := k) (by omega)
  change ScriptRange t.mem (data + 1 + word k) stop (tail.drop k) at view
  rw [BitVec.add_assoc, BitVec.add_comm 1, show word k + 1 = word (k + 1) from
    (BitVec.ofNat_add k 1).symm, shape] at view
  have h := prog.reader
  have reader : Reader p t.mem base sp guard (data + word (k + 1)) (97 :: rest).length :=
    ⟨Numeric.ViaNew.mapped run h.code h.exec extra.reader, h.exec, h.safe,
      clearSlots (h.script.1.field _ _ fit) (prog.script.1.field _ _ fit),
      ⟨Nat.mod_one _, extra.script.2.1.field (k + 1) 1 (by
        simp only [List.length_cons] at fit ⊢
        omega)⟩, h.read, h.write,
      ⟨h.cell.1, exit.check.2.1, h.cell.2.2⟩, h.key⟩
  exact readToken waiting frame exit prog.write prog.size prog.ptr reader last view
    (.inr (by decide))

end BtcLean.Impl.ISA.RV64.Eval.Copy
