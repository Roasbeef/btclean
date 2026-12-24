import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.Spend.SerializerSize
import BtcLean.Impl.ISA.X86.LegacyNeeds
import BtcLean.Impl.ISA.X86.LegacyReply
import BtcLean.Impl.ISA.X86.LegacyReturn
import BtcLean.Impl.ISA.X86.LegacyWorked

/-!
  # From the edited copy to the hash in calcSignatureHash on x86-64

  Checked claims:
  * The run from the allocation of the result returns the double hash of the
    signed transaction and the hash type in a new buffer.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (CopyBlocks CopiedTx)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.Spend.TxRead (body count Spans Sized)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx ptr cap : Word}
  {depth fee index cost : Nat} {I : Word → Prop} {start first mid : Memory} {method : UInt8}
  {code : Script} {b : CopyBlocks} {version time : BitVec 32} {s : State}

/-- From the allocation of the result to the return. -/
theorem deliver (needs : Needs p lib H depth fee I start)
    (e : Edited p H sp g depth I start first mid cost (copyOf sp b first tx) ptr
      (word code.code.val.length) cap link tx index method version time s.mem)
    (run : Runs (here + 593) sp g s) (copied : CopiedTx b first mid tx)
    (verAt : readLE first tx 4 = version.zeroExtend 64)
    (timeAt : readLE first (tx + 56) 4 = time.zeroExtend 64)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ first) first tx) (sized : Sized first tx)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr code.code.val.length)
    (stored : Stored ptr code.code.val first) (few : code.code.val.length < 2 ^ 31)
    (valid : index < count first (tx + 8))
    (regular : ¬(isSingle method.toUInt32 = true ∧ count first (tx + 32) ≤ index))
    (cached : writerAssert.Cached p H first) (back : link.toNat < 2 ^ 47)
    (room : cost + (H.charge 32 + fee) ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 248) g t ∧
      Hashed p H (digest (Codec.encode (Spend.LegacySigning.modified (body first tx) index code
        method.toUInt32) ++ Codec.encode method.toUInt32)) t.regs first t.mem ∧
      Kept p H layout sp g depth I start first [] (cost + (H.charge 32 + fee)) t.mem) s := by
  obtain ⟨capIn, w⟩ := e.working
  obtain ⟨d, deep, makes⟩ := needs.makes
  have some' := needs.deep
  have left := w.kept.effect.grown.room
  refine Served.block (askResult w.kept.rebase needs.code needs.user some' run)
    fun t ⟨at_, type⟩ => ?_
  refine Kept.make makes w.kept.rebase at_ needs.make deep (canonical (k := 605) (by decide))
    needs.type type (by change 0 + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun u run k own fresh => ?_
  change GoOwned p H _ I (u.regs 0) 32 u.mem at own
  have w1 := w.next k
  refine Served.block (askHash w1.kept.rebase needs.code needs.user some' run rfl)
    fun v ⟨q, kq, at_, arg⟩ => ?_
  obtain ⟨d, deep, hashes⟩ := needs.hashes
  have k2 := kq.entered at_ some'
  have w2 := w1.next (k2.forget (l' := work _ _ _ _ _ _ _ _ ++ [(240, 8, link)]) fun q mem => by
    rw [List.append_assoc]
    exact List.mem_append_right _ mem)
  have joined := k.join k2
  have rows := e.rows.still fun r one =>
    joined.same (.owned (w.objects.owned r (blocks_rows one)))
  have here_ := worked w2 at_ deep rows copied spans verAt timeAt source stored valid regular
  have size := Spend.SerializerSize.modified (body := body first tx) (index := index)
    (code := code) (hashType := method.toUInt32)
  have short := sized.short
  have spent : H.room first ≤ H.room v.mem + (cost + (0 + H.charge 32) + 0) :=
    w2.kept.effect.grown.room
  refine (hashes method.toUInt32 (sp + 64) v (at_.enter kq.frame needs.driver deep (by decide)
    (canonical (k := 668) (by decide))) (w2.kept.effect.cached cached)
    (arg ▸ k2.lot at_ deep (off := 200) (n := 20) (by decide) (by decide)) ?_ ?_ ?_
    here_.spans (here_.full sized.full) (by rw [here_.body]; omega) (by omega)).bind
    fun x ⟨back', bytes, effect⟩ => ?_
  · rw [arg]
    exact k2.holds (200, 8, _) (by field_mem)
  · rw [arg, BitVec.add_assoc]
    exact k2.holds (208, 8, _) (by field_mem)
  · rw [arg, BitVec.add_assoc]
    exact (k2.holds (216, 4, _) (by field_mem)).trans (by rfl)
  have down : v.regs 4 + 8 = sp := by rw [at_.1.stack, BitVec.sub_add_cancel]
  rw [down, here_.body] at bytes
  have k3 := kq.called at_ some' effect (of_decide_eq_true rfl) (by decide)
  have rest := k2.rebase.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  have final := (w.kept.join (k.join k3)).forget
    (l' := [(224, 8, u.regs 0), (240, 8, link)]) fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> field_mem
  have new : New p H (u.regs 0) 32 first u.mem := fresh.toNew.before w.kept.effect.grown
  have own := (own.after k2.effect.grown).after rest.effect.grown
  refine Served.block (leave final needs.code needs.user back (at_.back back') own new.free)
    fun y ⟨run, y0, y3, y1, mem_, k4⟩ => .done ⟨run, ⟨y3, y1, ?_, ?_⟩, ?_⟩
  · rw [y0, mem_, (moved_bytes _ _ _).2, bytes]
  · rw [y0, mem_]
    exact .of_owned (own.after (own.own (C := writerAssert) (List.mem_singleton_self _)
      (moved_bytes _ _ _).1).grown) new.free
  exact (k4.forget (l' := []) nofun).weaken (by change _ + (0 + H.charge 32 + (0 + fee)) ≤ _; omega)

end BtcLean.Impl.ISA.X86.Legacy
