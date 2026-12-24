import BtcLean.Impl.ISA.RV64.WitnessHashRequest
import BtcLean.Impl.ISA.RV64.WitnessHashMain
import BtcLean.Impl.ISA.RV64.WitnessHashReturn

/-!
  # The BIP143 signature hash of RV64 SignatureHash

  This joins the whole version-one path, from the entry of the linked
  function to its return. The calls to the six hash services, memcpy
  and memset follow their contracts, and the caller's cache holds the
  three hashes over the transaction. Every other step is a checked
  instruction.

  Checked claims:
  * The 32 bytes at the result pointer are the independent BIP143
    signature hash for every hash type.
  * The routine returns the result pointer to its caller's link with
    the callee-saved registers, the global pointer and the thread
    pointer unchanged.
  * Only the result and the routine's own stack change.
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



variable {p : Permissions} {sp cell tx row script data amt dst cache : Word} {x : UInt32}
  {i : Nat} {body : TxBody} {input : TxIn} {code : List UInt8} {amount : UInt64} {s : State}

/-- The state after SignatureHash returns the digest `hash`. -/
structure Returned (sp dst : Word) (hash : List UInt8) (s u : State) : Prop where
  /-- Control resumes at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- A0 is the result pointer. -/
  result : u.regs 10 = dst
  /-- The callee-saved and platform registers are restored. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- The result buffer holds the digest. -/
  digest : argument u.mem dst 32 = hash
  /-- Only the result and the routine's stack have changed. -/
  mem : Changes [(dst, 32), (sp + below.1, 4928)] s.mem u.mem

/-- The three slots cover the range that the first block clears. -/
private theorem parted {m heap : Memory} (h : Changes (spots sp [hashes]) m heap) :
    Changes (spots sp selecting) m heap := by
  intro y gap
  refine h y fun r mem => ?_
  obtain rfl : r = (sp + 176#64, 96) := by simpa [spots, hashes] using mem
  have one := gap (sp + 176#64, 32) (by simp [spots, selecting])
  have two := gap (sp + 208#64, 32) (by simp [spots, selecting])
  have three := gap (sp + 240#64, 32) (by simp [spots, selecting])
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two three ⊢
  omega

private theorem slots_within : Within slots := by decide

private theorem slots_apart : ∀ q ∈ slots, ∀ r ∈ selecting ++ writing,
    ∀ j : Fin q.2, r.2 ≤ (q.1 + BitVec.ofNat 64 j.val - r.1).toNat := by decide

/-- From its entry to its return, RV64 SignatureHash stores the BIP143
signature hash of the input at the given index. -/
theorem signatureHash
    (r : Request p sp cell s tx row script data amt dst cache i body input code amount x) :
    Served p (library p) (Returned sp dst (witnessV0Body code amount body i x).bytes s) s := by
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  obtain ⟨s1, path1, pc1, top1, mem1, a8, a9, a19, a21, a3, a4, a17⟩ := r.enter
  have env1 := r.env.trace path1
  rw [← mem1] at done held
  have in0 : Within [(0#64, 832)] := by decide
  have ops := r.operands.after done in0
  have out32 := r.operands.header.field 32 8 (by decide)
  have out24 := r.operands.header.field 24 8 (by decide)
  have slot : readLE s1.mem (sp + 48#64) 8 = s.regs 14 := held.regs (48#64, 14) (by simp [table])
  have back : readLE s1.mem (sp + 56#64) 8 = s.regs 10 := held.regs (56#64, 10) (by simp [table])
  have pt : Point sp s1.mem [] s1.regs 942#64 s1 := ⟨pc1, top1, fun _ _ => rfl, Changes.refl⟩
  obtain ⟨s2, path2, pc2, top2, kept2, b17, b15, mem2⟩ :=
    clearSite pt env1 slot (fun none => r.cached.some (a17.symm.trans none))
  obtain ⟨blanked, zeros⟩ := blank_spec s1.mem sp
  rw [← mem2] at blanked zeros
  have route : Route p sp s1.mem cache tx (s.regs 14) x i body := {
    env := env1
    slot := slot
    kind := r.typeArg
    cached := r.cached.after done in0
    header := r.operands.header
    even := r.aligned.tx
    gap := by rw [out32.keep done in0, out24.keep done in0]; exact r.outputGap
    count := r.outputCount
    small := r.valid.2
    cell := r.five
    inverse := (r.five.keep done in0).trans r.outputInverse }
  have seat : Seat sp s.regs script amt tx i s1.mem (put s1.regs 18 (s.regs 14 &&& 30))
      zeroHash zeroHash zeroHash 980#64 s2 :=
    ⟨⟨pc2, top2, kept2, parted blanked⟩, a8, a9, a19, a21,
      ⟨a3, a4⟩, zeros⟩
  refine .code (path1.trans path2) (route.primed seat rfl b15 (b17.trans a17)
    (fun single out at_ => ?_) fun g s3 h3 a20 a23 a22 => ?_)
  · obtain ⟨row, data, eq, even, rec⟩ := r.output single out at_
    exact ⟨row, data, by rw [out24.keep done in0]; exact eq, even, rec.after done in0⟩
  refine h3.digest ⟨a20, a23, a22⟩ env1 ops r.aligned (by rw [slot]; exact r.typeArg)
    (back.trans r.destArg) r.write r.dest fun v pc top gp tp change digest => ?_
  have sound : Within (selecting ++ writing) := by decide
  have env3 : Env p sp v.mem := by
    refine env1.after change fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact r.write
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      exact env1.store o.1 o.2 (sound o inside)
  have away {a : Word} {n : Nat} (one : DisjointRead dst 32 a n)
      (two : Clear (spots sp (selecting ++ writing)) a n) :
      Clear ((dst, 32) :: spots sp (selecting ++ writing)) a n := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one
    · exact two q mem
  have link := (change.read (away r.apart.1 (r.got.2.clear sound))).trans
    ((r.got.keep done in0).trans r.gotEntry)
  have guard := (change.read (away r.apart.2 (r.guard.2.clear sound))).trans
    (r.guard.keep done in0)
  have rest := held.after change fun q mem =>
    away (r.dest.2.clear slots_within (sp + q.1, q.2) (List.mem_map.mpr ⟨q, mem, rfl⟩)).flip
      (clearSpot sp q.1 q.2 (slots_apart q mem))
  obtain ⟨c, q, mem⟩ := v
  obtain rfl : c = here + 788#64 := pc
  obtain ⟨u, path, e1, e2, e3, e4, e5⟩ := finish env3 top rest ⟨by decide, r.got.1⟩ link
    ⟨r.round, r.guard.1⟩ guard r.link ⟨gp, tp⟩
  refine .code path (.done ⟨e1, e3.trans r.top.symm, e4.trans r.destArg, e5, ?_, ?_⟩)
  · rw [e2, digest, witnessV0Body, ite_eq_left r.valid.1]
    rfl
  · rw [e2]
    have first := spots_block (z := zone) (rs := []) (os := [(0#64, 832)]) done in0
    exact (first.mono (by simp)).trans (spots_block (z := zone) (rs := [(dst, 32)]) change sound)

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
