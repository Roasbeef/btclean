import BtcLean.Impl.ISA.X86.WitnessHashRoute
import BtcLean.Impl.ISA.X86.WitnessHashEntry

/-!
  # A version-zero witness call of x86-64 SignatureHash

  The request collects the registers, the two stack arguments and the
  caller's objects at the linked entry. All caller ranges lie outside
  the stack block that the routine uses.

  Checked claims:
  * The prologue and the two tests lead to the BIP143 block with every
    argument in its register or local slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs dst : Word} {m heap : Memory} {G : Nat → Word}
  {x : UInt32} {i : Nat} {body : TxBody} {s t u : State} {post : State → Prop}
  {rs : List (Word × Nat)}

/-- A call of SignatureHash for a version-zero witness signature. The
stack pointer at entry is `sp + 792`. -/
structure Request (p : Permissions) (sp : Word) (s : State)
    (tx row script data amt dst cache : Word) (i : Nat) (body : TxBody) (input : TxIn)
    (code : List UInt8) (amount : UInt64) (hashType : UInt32) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 792#64
  /-- The code is mapped and the stack block may be used. -/
  env : Env p sp s.mem
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The frame, the link and the two stack arguments are readable. -/
  stack : UserSpan p.readable sp 816
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 792#64) 8).toNat < 2 ^ 47
  /-- The signature version is WITNESS_V0. -/
  version : readLE s.mem (sp + 800#64) 4 = 1
  /-- The second stack argument is the cache. -/
  cacheArg : readLE s.mem (sp + 808#64) 8 = cache
  /-- The cache holds the hashes over this transaction. -/
  cached : Cached p sp s.mem cache body
  /-- The thread's stack guard is a caller range. -/
  tls : Foreign p sp (s.fsBase + 40#64) 8
  /-- RDI is the result pointer. -/
  destArg : s.regs 7 = dst
  /-- RSI is the script object. -/
  scriptArg : s.regs 6 = script
  /-- RDX is the transaction. -/
  txArg : s.regs 2 = tx
  /-- ECX is the input index. -/
  indexArg : (s.regs 1).truncate 32 = BitVec.ofNat 32 i
  /-- R8D is the hash type. -/
  typeArg : (s.regs 8).truncate 32 = hashType.toBitVec
  /-- R9 is the amount pointer. -/
  amountArg : s.regs 9 = amt
  /-- The caller's values. -/
  operands : Operands p sp s.mem tx row script data amt i body input code amount
  /-- The input vector has one 104-byte record for each input. -/
  inputGap : (readLE s.mem (tx + 8#64) 8).toNat =
    (readLE s.mem tx 8).toNat + 104 * body.inputs.val.length
  /-- The input count is in the supported range. -/
  inputCount : body.inputs.val.length ≤ 2 ^ 15
  /-- The output vector has one 40-byte record for each output. -/
  outputGap : (readLE s.mem (tx + 32#64) 8).toNat =
    (readLE s.mem (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  outputCount : body.outputs.val.length ≤ 2 ^ 17
  /-- For SINGLE the output at the index has a record. -/
  output : ∀ out, isSingle hashType = true → body.outputs.val[i]? = some out →
    ∃ row data, readLE s.mem (tx + 24#64) 8 + word (40 * i) = row ∧
      OutputRow p sp s.mem row data out
  /-- The result buffer is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign p sp dst 32
  /-- It overlaps neither the return link nor the guard. -/
  apart : DisjointRead dst 32 (sp + 792#64) 8 ∧ DisjointRead dst 32 (s.fsBase + 40#64) 8

/-- The shared prologue and the two tests lead to the BIP143 block. -/
theorem Request.enter {tx row script data amt cache : Word} {input : TxIn} {code : List UInt8}
    {amount : UInt64}
    (r : Request p sp s tx row script data amt dst cache i body input code amount x) :
    CheckedArrives p s (fun u => u.pc = here + 1296#64 ∧ u.regs 4 = sp ∧ u.fsBase = s.fsBase ∧
      u.mem = framed s.mem sp s.fsBase s.regs ∧ u.regs 3 = script ∧ u.regs 9 = amt ∧
      u.regs 14 = word i ∧ u.regs 15 = tx ∧ u.regs 2 = cache) := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp r.operands.signed
  have small := r.inputCount
  have env := r.env
  have own := env.store 0#64 792 (by decide)
  rw [BitVec.add_zero] at own
  have guard := r.tls.2.clear (os := [(0#64, 792)]) (by decide) (sp + 0#64, 792) (by simp [spots])
  rw [BitVec.add_zero] at guard
  have done := framed_changes s.mem sp s.fsBase s.regs
  have ops := r.operands.after done (by decide)
  have next := r.operands.header.field 8 8 (by decide)
  have first := r.operands.header.head 8 (by decide)
  have gap := r.inputGap
  rw [← next.keep done (by decide), ← first.keep done (by decide)] at gap
  have number : ((s.regs 1).truncate 32).zeroExtend 64 = word i := by
    rw [r.indexArg]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  obtain ⟨pc, g, f, m, fs⟩ := s
  obtain rfl : pc = here := r.pc
  obtain ⟨user, s1, path1, pc1, tls1, mem1, top1, a15, a14, a3, a6, a7, a8, a9⟩ :=
    LegacyHash.save (fs := fs) (f := f) env.text.1 env.text.2 r.top own
  have env1 := env.trace path1
  obtain ⟨c1, g1, f1, m1, fs1⟩ := s1
  obtain rfl : c1 = here + 40 := pc1
  obtain rfl : fs1 = fs := tls1
  have keep : Changes (spots sp [(0#64, 792)]) m m1 := by
    obtain rfl : m1 = LegacyHash.spills m sp g := mem1
    exact Changes.framed (LegacyHash.spills_frame m sp g) (by simp [spots])
  obtain ⟨-, s2, path2, pc2, tls2, mem2, top2, b15, b14, b3, b6, b1, b2, b9⟩ :=
    LegacyHash.saveLocals (fs := fs1) (f := f1) env1.text.1 env1.text.2 top1 own
      (r.stack.field 800 4 (by decide)) (r.stack.field 808 8 (by decide)) r.tls.1 guard
  obtain ⟨c2, g2, f2, m2, fs2⟩ := s2
  obtain rfl : c2 = here + 87 := pc2
  obtain rfl : fs2 = fs1 := tls2
  have thread : readLE m1 (fs2 + 40#64) 8 = readLE m (fs2 + 40#64) 8 :=
    r.tls.keep keep (by decide)
  have same : m2 = framed m sp fs2 g := by
    have pack {n n' : Memory} {a a' b b' c c' d d' : Word} (e0 : n = n') (e1 : a = a')
        (e2 : b = b') (e3 : c = c') (e4 : d = d') :
        LegacyHash.locals n sp a b c d = LegacyHash.locals n' sp a' b' c' d' := by
      rw [e0, e1, e2, e3, e4]
    exact Eq.trans mem2 (pack mem1 a7 a14 a8 thread)
  have one : g2 1 = 1 := by
    have v : readLE m1 (sp + 800#64) 4 = 1 :=
      (keep.read (clearSpot sp 800#64 4 (by decide))).trans r.version
    exact (b1.trans (congrArg (resize false) v)).trans (by decide)
  have two : g2 2 = cache :=
    b2.trans ((keep.read (clearSpot sp 808#64 8 (by decide))).trans r.cacheArg)
  have env2 := env1.trace path2
  subst same
  obtain ⟨-, s3, path3, pc3, tls3, mem3, top3, c15, c14, c3, c9, c2⟩ :=
    versionTest (fs := fs2) (f := f2) env2.text.1 env2.text.2 ((b15.trans a15).trans r.txArg)
      ((b14.trans a14).trans number) (b6.trans a6) one
      (r.operands.header.head 16 (by decide)).1 gap small lt
  exact ⟨by dsimp only; decide, s3, (path1.trans path2).trans path3, pc3, top3.trans top2,
    tls3, mem3,
    c3.trans ((b3.trans a3).trans r.scriptArg), c9.trans ((b9.trans a9).trans r.amountArg), c14,
    c15, c2.trans two⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
