import BtcLean.Impl.ISA.RV64.WitnessHashPrimed
import BtcLean.Impl.ISA.RV64.WitnessHashFinish

/-!
  # From the three hashes to the RV64 BIP143 digest

  The main context is cleared by thirteen stores and passed to its
  constructor. The preimage and the two hash passes follow.

  Checked claims:
  * Once the slots hold the three hashes, the routine stores the BIP143
    digest at the result pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library saved)

set_option maxRecDepth 65536


variable {p : Permissions} {sp dst script amt tx : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {x : UInt32} {i : Nat} {body : TxBody} {t : State} {post : State → Prop}

/-- The context after its thirteen words are cleared. -/
def cleared (m : Memory) (sp : Word) : Memory :=
  [504#64, 512, 520, 528, 536, 544, 552, 560, 568, 576, 584, 592, 600].foldl
    (fun m o => storeLE 8 m (sp + o) 0) m

/-- Only the context changes. -/
theorem cleared_changes (m : Memory) (sp : Word) :
    Changes (spots sp writing) m (cleared m sp) := by
  have step {a b : Memory} (h : Changes (spots sp writing) a b) (o v : Word)
      (fit : (o - ctxAt).toNat + 8 ≤ 104) :
      Changes (spots sp writing) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (ctxAt, 104)) (by simp [writing]) fit b v)
  unfold cleared
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 13
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The main context is cleared and passed to its constructor. -/
theorem mainSite (h : Point sp m rs g 1376#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => Call .construct sp (put g 18 (sp + ctxAt)) (cleared t.mem sp)
      (sp + ctxAt) 1436#64 u ∧ True) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, by rv_writes kept with [put_apply]⟩, trivial⟩

/-- From the main constructor to the guard check the routine stores the
BIP143 digest. The platform registers keep their values. -/
theorem Seat.digest {b : Nat → Word} {row data : Word} {input : TxIn} {code : List UInt8}
    {amount : UInt64} (h : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x) 1376#64 t)
    (slots : g 20 = sp + 176#64 ∧ g 23 = sp + 208#64 ∧ g 22 = sp + 240#64) (env : Env p sp m)
    (ops : Operands p sp m tx row script data amt i body input code amount)
    (even : Aligned tx row script amt)
    (kind : (readLE m (sp + 48#64) 8).truncate 32 = x.toBitVec)
    (slot : readLE m (sp + 56#64) 8 = dst)
    (write : Span p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, v.pc = here + 788#64 → v.regs 2 = sp → v.regs 3 = b 3 → v.regs 4 = b 4 →
      Changes ((dst, 32) :: spots sp (selecting ++ writing)) m v.mem →
      argument v.mem dst 32 = Sha256.sha256d (witnessV0Preimage code amount body i x) →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have fit : Within selecting := by decide
  have e1 := env.within h.mem fit
  refine Point.construct (h.rebase (spots sp writing)) e1.writer (mainSite h.toPoint e1)
    (cleared_changes _ _) (by decide) fun t1 h1 => ?_
  refine message (g := put g 18 (sp + ctxAt)) e1 (ops.after h.mem fit)
    ((congrArg (·.truncate 32) (h.mem.read (clearSpot sp 48#64 8 (by decide)))).trans kind)
    h.slots.prevouts h.slots.sequences h.slots.outputs even
    ⟨h.script, h.index, rfl, h.amount, slots.1, h.tx, slots.2.2, slots.2.1⟩ h1 fun t2 h2 => ?_
  refine hashed e1 h2 rfl ((h.mem.read (clearSpot sp 56#64 8 (by decide))).trans slot) write dest
    fun v pt out => ?_
  refine next v pt.pc pt.top ((pt.kept 3 (by decide)).trans h.fixed.1)
    ((pt.kept 4 (by decide)).trans h.fixed.2) ?_ out
  refine (h.mem.mono fun q mem => ?_).trans (pt.mem.mono fun q mem => ?_)
  · simp only [spots, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · simp only [spots, List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
