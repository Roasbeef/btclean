import BtcLean.Impl.ISA.X86.SchnorrHashAnnex
import BtcLean.Impl.ISA.X86.SchnorrHashClose
import BtcLean.Impl.ISA.X86.SchnorrHashEntry
import BtcLean.Impl.ISA.X86.SchnorrHashScript

/-!
  # x86-64 SignatureHashSchnorr computes the BIP341 signature hash

  The routine writes the epoch byte and the fields of the message to a
  copy of the context for the tag. The digest is the tagged hash of the
  message.

  Checked claims:
  * The routine returns true and the reference hash when BIP341 defines
    one, for the key path and for tapscript.
  * It returns false when the hash type is not defined and when SINGLE
    has no output at the index of the input.
  * It fills the cache for the signed output with a valid entry.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension taproot)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst exec tx row cache_ coin data : Word} {s : State}
  {i : Nat} {input : TxIn} {outs : List TxOut} {out : TxOut} {kind : UInt8}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {ref : Tx}

/-- The state before the first hash block. The live registers have the
values of the arguments. -/
private theorem reach {body : TxBody}
    (r : Request p sp s dst exec tx row cache_ coin data i body input outs out kind annex ext) :
    ∃ u, CheckedTrace p s u ∧ Point routine sp s.fsBase (started sp s) [] u.regs 224#64 u ∧
      resize false (u.regs 1) = word i ∧ u.regs 3 = tx ∧
      u.regs 5 = (if ext.isSome then 3 else 2) ∧ u.regs 11 = flagged ext.isSome ∧
      u.regs 12 = exec ∧ u.regs 13 = word i ∧ u.regs 14 = cache_ ∧
      (u.regs 15).truncate 8 = kind.toBitVec := by
  have in0 : Within routine [(0#64, 424)] := by decide
  have done := framed_changes s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs
  have ops := r.operands.after done in0
  have cached := r.prepared.after done in0
  have entry := enter (f := s.flags) r.env r.top (r.stack.field 432 12 (by decide)) r.guard
    r.cacheArg r.versionArg
  obtain ⟨-, u, path, pc, top, tls, mem, a3, a5, a11, a12, a14, a15, a1⟩ := entry
  have start : s = ⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  rw [← start] at path
  obtain ⟨pc_, q, f, heap, seg⟩ := u
  replace pc : pc_ = here + 98#64 := pc
  replace mem : heap = started sp s := mem
  replace tls : seg = s.fsBase := tls
  subst pc mem tls
  have low : resize false (q 1) = word i := by
    rw [show q 1 = s.regs 1 from a1, resize]
    simp only [Bool.false_eq_true, ↓reduceIte, r.indexArg, word]
    have := ops.valid.2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have first := r.operands.header.head 8 (by decide)
  have last := r.operands.header.field 8 8 (by decide)
  have more := tests (f := f) (fs := s.fsBase) (r.env.within done in0) (a3.trans r.txArg) low a14
    first.1 last.1 ops.inputGap ops.inputCount ops.valid.1
    (r.prepared.area.field 160 1 (by decide)).1 cached.ready
    (r.prepared.area.field 288 1 (by decide)).1 cached.spent
  obtain ⟨-, v, path', pc', mem', tls', b13, rest⟩ := more
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at rest
  obtain ⟨b1, b3, b4, b5, b11, b12, b14, b15⟩ := rest
  have all : CheckedTrace p s v := path.trans path'
  refine ⟨v, all, ⟨pc', b4.trans top, fun _ _ => rfl, tls', all.direction.trans r.direction,
    by rw [mem']; exact Changes.refl⟩, (congrArg (resize false) b1).trans low,
    b3.trans (a3.trans r.txArg), ?_, b11.trans a11, b12.trans (a12.trans r.execArg), b13,
    b14.trans a14, ?_⟩
  · rw [b5.trans a5, resize, r.versionArg]
    cases ext.isSome <;> rfl
  · rw [b15.trans a15]
    exact (low_half _).trans r.typeArg

/-- From its entry to its return, x86-64 SignatureHashSchnorr computes
the BIP341 signature hash of the input at the given index. -/
theorem signatureHashSchnorr
    (r : Request p sp s dst exec tx row cache_ coin data i ref.body input outs out kind
      annex ext) :
    Served p (library p)
      (Reply p sp s dst exec i ref.body annex ext (taproot outs ref i kind annex ext)) s := by
  have in0 : Within routine [(0#64, 424)] := by decide
  have done := framed_changes s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs
  have env1 := r.env.within done in0
  have ops1 := r.operands.after done in0
  have cached1 := r.prepared.after done in0
  have given1 := r.given.after done in0
  obtain ⟨s1, path1, pt, a1, a3, a5, a11, a12, a13, a14, a15⟩ := reach r
  have undefined (no : ¬MessageDefined ref.body outs i kind) :
      taproot outs ref i kind annex ext = none :=
    taproot_eq_none_of_not_messageDefined annex ext no
  have wide_i : resize false (word i) = word i := by
    rw [← a1]
    simp [resize]
  refine .code path1 (opened (k := 64) env1 pt r.tagArea
    (r.tag.changes done (r.tagArea.2.clear in0)) (by rw [tagPrefix_length]) (by decide)
    fun s2 l2 ctx2 flag2 index2 h2 => ?_)
  rw [a11, flagged_byte] at flag2
  rw [a1] at index2
  refine headed env1 ops1 h2 ctx2 flag2 index2 wide_i (flagged_byte _) a3 a15 (by decide)
    (fun bad u hu => ?_) (fun valid u3 l3 w slots3 f3 i3 h3 => ?_)
  · refine r.close true hu (hu.mem.mono (local_total (by decide))) ?_ ?_
      (given1.after hu.mem (by decide))
    all_goals
      rw [undefined fun d => by simp [d.1] at bad]
      simp
  refine shared env1 cached1 given1 valid h3 slots3 f3 i3 wide_i a14 a12 (by decide)
    fun u4 l4 slots4 annex4 index4 h4 => ?_
  refine pointed env1 ops1 cached1 h4 slots4 annex4 index4 a3 a14 a13 (by decide)
    fun u5 l5 v late h5 => ?_
  refine annexed env1 given1 h5 late a12 (by decide) fun u6 h6 => ?_
  refine single env1 ops1 given1 r.cacheWrite h6 late.1 late.2.1 a3 a13 a12 (by decide)
    (fun one no u hu => ?_) (fun found u7 m7 l7 v7 c7 env7 given7 ctx7 h7 => ?_)
  · refine r.close true hu (hu.mem.mono (local_total (by decide))) ?_ ?_
      (given1.after hu.mem (by decide))
    all_goals
      rw [undefined fun d => no (d.2.2 one)]
      simp
  have all : Changes (total dst exec sp) (started sp s) m7 := by
    refine c7.mono fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
    · exact local_total (by decide) q mem
  refine extended env7 given7.area given7.leaf h7 ctx7 a12 a5 (by decide) fun u8 v8 h8 => ?_
  have slot : readLE m7 (sp + 16#64) 8 = dst :=
    ((all.read (r.slots_clear (16#64, 8) (by decide))).trans
      (held.regs (16#64, 7) (by decide))).trans r.destArg
  refine delivered env7 h8 ctx7 slot r.write r.dest fun u9 h9 digest => ?_
  have defined : MessageDefined ref.body outs i kind := ⟨valid, r.prepared.count, found⟩
  have sum := taproot_message annex ext defined r.operands.signed r.prepared.signed
  obtain ⟨hash, eq, bytes⟩ := Option.map_eq_some_iff.mp sum
  have given9 : ExecData (user p) routine.zone sp u9.mem exec i ref.body annex ext := by
    refine given7.keep h9.mem fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact r.apart.2.2
    · exact given7.area.2.clear (by decide) q mem
  refine r.close false h9 (all.trans (h9.mem.mono fun q mem => ?_)) ?_ ?_ given9
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · exact local_total (by decide) q mem
  · rw [eq]
    rfl
  · intro x at_
    obtain rfl := Option.some.inj (eq.symm.trans at_)
    rw [digest, bytes]
    simp only [message, header, List.append_assoc]

end BtcLean.Impl.ISA.X86.SchnorrHash
