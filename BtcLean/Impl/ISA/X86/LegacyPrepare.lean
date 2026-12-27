import BtcLean.Impl.ISA.X86.CloneRun
import BtcLean.Impl.ISA.X86.LegacyNeeds
import BtcLean.Impl.ISA.X86.LegacySetup
import BtcLean.Impl.ISA.X86.LegacyWorked

/-!
  # The copy and the edits of calcSignatureHash on x86-64

  Checked claims:
  * The run from the call of shallowCopyTx to the allocation of the result
    makes the working copy and edits it for the hash type.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (CopyBlocks CopiedTx)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.Spend.TxRead (count Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx ptr len cap : Word}
  {depth fee index cost : Nat} {I : Word → Prop} {start mem m : Memory} {method : UInt8}
  {s : State}

/-- A 4-byte word as a widened one. -/
private theorem half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- From the call of shallowCopyTx to the end of the edits. The steps count
from the memory at this call. -/
theorem prepare (needs : Needs p lib H depth fee I start)
    (h : Kept p H layout sp g depth I start mem (script ptr len cap link tx (kindOf method) index)
      cost m)
    (at_ : Enters btcdAMD64ShallowCopyTxBase (here + 148) sp g m s) (r0 : s.regs 0 = tx)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ s.mem) s.mem tx)
    (enough : len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) (valid : index < count s.mem (tx + 8))
    (regular : ¬(isSingle method.toUInt32 = true ∧ count s.mem (tx + 32) ≤ index))
    (room : Clone.charge H s.mem tx ≤ H.room s.mem) :
    Served p lib (fun t => ∃ b mid version time, Runs (here + 593) sp g t ∧
      Edited p H sp g depth I start s.mem mid (Clone.charge H s.mem tx) (copyOf sp b s.mem tx) ptr
        len cap link tx index method version time t.mem ∧ CopiedTx b s.mem mid tx ∧
      readLE s.mem tx 4 = version.zeroExtend 64 ∧
      readLE s.mem (tx + 56) 4 = time.zeroExtend 64) s := by
  obtain ⟨d, deep, clone⟩ := needs.clone
  have some' := needs.deep
  have k := (h.entered at_ some').rebase
  refine (Clone.shallowCopyTx_run (at_.enter h.frame clone.code (d := 240 + d) deep (by decide)
    (canonical (k := 148) (by decide))) clone le_rfl
    (spans.mono fun _ => k.lends at_ deep (by decide)) room r0).bind
    fun t ⟨back, ⟨b, out⟩, effect⟩ => ?_
  have k1 := k.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  rw [Nat.zero_add] at k1
  have pairs := out.records.apart
  have objects : GoObjects p H ⟨sp, depth, layout.top⟩ I (blocks (copyOf sp b s.mem tx)) s.mem
      t.mem := {
    owned := fun r mem => (out.fresh r mem).owned k.frame
    free := fun r mem => (out.fresh r mem).free
    apart := pairs }
  refine Served.block (setup k1.rebase needs.code needs.user (at_.back back)
    (out.version.trans (half _ _)) out.ins.1 out.ins.2.1 out.ins.2.2 out.outs.1 out.outs.2.1
    out.outs.2.2 (out.lockTime.trans (half _ _))) fun u ⟨run, u0, u2, u6, u8, u9, u10, k2⟩ => ?_
  have same (r : Word × Nat) (mem : r ∈ blocks (copyOf sp b s.mem tx)) :=
    k2.same (.owned (objects.owned r mem))
  have copied : CopiedTx b s.mem u.mem tx := {
    input := out.records.input.after (same (b.inRow, 96 * count s.mem (tx + 8))
      (.tail _ (.tail _ (.head _)))) (same (b.ins, 8 * count s.mem (tx + 8)) (.head _))
    output := out.records.output.after (same (b.outRow, 32 * count s.mem (tx + 32))
      (.tail _ (.tail _ (.tail _ (.head _))))) (same (b.outs, 8 * count s.mem (tx + 32))
      (.tail _ (.head _)))
    apart := pairs }
  have start_ := k1.join k2
  rw [Nat.add_zero] at start_
  have working : Working p H sp g depth I start s.mem _ _ (copyOf sp b s.mem tx) u.mem := {
    kept := start_
    objects := objects.after k2.effect.grown
    slotsIn := copied.input.slots
    slotsOut := copied.output.slots }
  exact (Served.block (edits working needs.code needs.user needs.flag some' valid regular enough run
    u0 u2 u6 u8 u9 u10) fun v ⟨run, edited⟩ => .done
      ⟨b, u.mem, _, _, run, edited, copied, half _ _, half _ _⟩)

end BtcLean.Impl.ISA.X86.Legacy
