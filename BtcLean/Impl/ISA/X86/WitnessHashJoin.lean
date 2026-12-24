import BtcLean.Impl.ISA.X86.WitnessHashRequest

/-!
  # The BIP143 signature hash of x86-64 SignatureHash

  This joins the whole version-one path, from the entry of the linked
  function to its return. The six calls to the hash services follow
  their contract, and the caller's cache holds the three hashes over
  the transaction. Every other step is a checked instruction.

  Checked claims:
  * The 32 bytes at the result pointer are the independent BIP143
    signature hash for every hash type.
  * The routine returns the result pointer to its caller's link with
    the callee-saved registers and the thread base restored.
  * Only the result and the routine's own stack change.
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

private theorem constructUser : coreAMD64Sha256CtorBase.toNat < 2 ^ 47 := by decide

/-- The main context is cleared and passed to its constructor. -/
theorem mainSite (h : Point sp fs m rs G 1493#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => Call .construct sp fs
      (fun j => if j = 5 then sp + ctxAt else G j)
      (repeatWord t.mem (sp + ctxAt) 13 0) (sp + ctxAt) 1527#64 u ∧ True) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  have room := env.store ctxAt 104 (by decide)
  x86_block code
  have c13 : BitVec.zeroExtend 64 (BitVec.truncate 32 (13 : Word)) = 13 := by decide
  have c0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) = 0 := by decide
  simp only [top, zeroAdd, c13, c0]
  rw [ite_eq_left]
  rotate_left
  · exact ⟨df, room.1⟩
  refine ⟨room, ?_⟩
  dsimp only
  have next : Mapped here coreAMD64SignatureHash (repeatWord mem (sp + ctxAt) 13 0) := by
    have apart := codeAway room ex
    intro i hi
    exact (repeatWord_outside (apart _ hi)).trans (code _ hi)
  x86_block next
  simp only [top, zeroAdd]
  exact ⟨env.push, constructUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rfl,
    saved_all.mpr ⟨k3, rfl, k12, k13, k14, k15⟩⟩⟩

/-- From the main constructor to the guard check the routine stores the
BIP143 digest. -/
theorem Primed.digest {tx row script data amt : Word} {input : TxIn} {code : List UInt8}
    {amount : UInt64} (h : Primed sp fs m G body i x t) (env : Env p sp m)
    (ops : Operands p sp m tx row script data amt i body input code amount)
    (kind : (readLE m (sp + 44#64) 4).truncate 32 = x.toBitVec)
    (slot : readLE m (sp + 48#64) 8 = dst)
    (g3 : G 3 = script) (g13 : G 13 = amt) (g14 : G 14 = word i) (g15 : G 15 = tx)
    (write : UserSpan p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, v.pc = here + 1107#64 → v.regs 4 = sp → v.fsBase = fs →
      v.directionFlag = false →
      Changes ((dst, 32) :: spots sp (selecting ++ writing)) m v.mem →
      argument v.mem dst 32 = Sha256.sha256d (witnessV0Preimage code amount body i x) →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have fit : Within selecting := by decide
  have e1 := env.within h.mem fit
  have live (j : Nat) (q : j ∈ [3, 13, 14, 15]) := h.live j q
  have pt : Point sp fs t.mem (spots sp writing) t.regs 1493#64 t :=
    ⟨h.pc, h.top, fun _ _ => rfl, h.tls, h.direction, Changes.refl⟩
  refine Point.construct pt e1.writer (mainSite pt e1)
    (fun y gap => repeatWord_outside (gap (sp + ctxAt, 104) (by simp [spots, writing])))
    (by decide) fun t1 h1 => ?_
  refine message (g := fun j => if j = 5 then sp + ctxAt else t.regs j) e1 (ops.after h.mem fit)
    ((congrArg (·.truncate 32) (h.mem.read (clearSpot sp 44#64 4 (by decide)))).trans kind)
    h.slots.prevouts h.slots.sequences h.slots.outputs
    ⟨(live 3 (by decide)).trans g3, rfl, (live 13 (by decide)).trans g13,
      (live 14 (by decide)).trans g14, (live 15 (by decide)).trans g15⟩ h1 fun t2 h2 => ?_
  refine hashed e1 h2 rfl ((h.mem.read (clearSpot sp 48#64 8 (by decide))).trans slot) write dest
    fun v pt3 out => ?_
  refine next v pt3.pc pt3.top pt3.tls pt3.direction ?_ out
  refine (h.mem.mono fun q mem => ?_).trans (pt3.mem.mono fun q mem => ?_)
  · simp only [spots, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · simp only [spots, List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ mem)

/-- The state after SignatureHash returns the digest `hash`. -/
structure Returned (sp dst : Word) (hash : List UInt8) (s u : State) : Prop where
  /-- Control resumes at the caller's link. -/
  pc : u.pc = readLE s.mem (s.regs 4) 8
  /-- The link is popped. -/
  top : u.regs 4 = s.regs 4 + 8
  /-- RAX is the result pointer. -/
  result : u.regs 0 = dst
  /-- The callee-saved registers are restored. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- The thread base is unchanged. -/
  tls : u.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The result buffer holds the digest. -/
  digest : argument u.mem dst 32 = hash
  /-- Only the result and the routine's stack have changed. -/
  mem : Changes [(dst, 32), (sp + below.1, 4896)] s.mem u.mem

/-- Writes at offsets inside the block change only the block. -/
theorem spots_block {os : List (Word × Nat)} (h : Changes (rs ++ spots sp os) m heap)
    (fit : Within os) : Changes (rs ++ [(sp + below.1, 4896)]) m heap := by
  intro y gap
  have outside : 4896 ≤ (y - (sp + below.1)).toNat :=
    gap (sp + below.1, 4896) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have zero : y + BitVec.ofNat 64 0 = y := BitVec.add_zero y
  have away : Away sp y 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    rw [zero]
    exact outside
  refine h y fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact gap q (List.mem_append_left _ mem)
  · have := away.clear fit q mem 0 Nat.one_pos
    rwa [zero] at this

/-- With the guard intact the epilogue returns to the caller. -/
theorem finish {link fs : Word} {g : Nat → Word} {f : Flags}
    (held : Kept m sp (readLE m (fs + 40) 8) s.regs)
    (env : Env p sp m) (top : g 4 = sp)
    (stack : UserSpan p.readable sp 800) (tls : UserSpan p.readable (fs + 40) 8)
    (back : readLE m (sp + 792) 8 = link) (user : link.toNat < 2 ^ 47) :
    ∃ u, CheckedTrace p ⟨here + 1107, g, f, m, fs⟩ u ∧ u.pc = link ∧ u.mem = m ∧ u.fsBase = fs ∧
      u.regs 4 = sp + 800 ∧ u.regs 0 = s.regs 7 ∧ ∀ j ∈ saved, u.regs j = s.regs j := by
  have same : readLE m (sp + 728) 8 = readLE m (fs + 40) 8 := held.guard
  have valid : (readLE m (sp + 792) 8).toNat < 2 ^ 47 := by
    rw [back]
    exact user
  have ret := LegacyHash.leave (fs := fs) (f := f) env.text.1 env.text.2 top stack tls same valid
  obtain ⟨v, u, path, -, step, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -⟩ := ret
  exact ⟨u, path.tail step, r1.trans back, r2, r3, r4, r5.trans held.dest,
    saved_all.mpr ⟨r6.trans held.rbx, r7.trans held.rbp, r8.trans held.r12, r9.trans held.r13,
      r10.trans held.r14, r11.trans held.r15⟩⟩

/-- From its entry to its return, x86-64 SignatureHash stores the BIP143
signature hash of the input at the given index. -/
theorem signatureHash {tx row script data amt cache : Word} {input : TxIn} {code : List UInt8}
    {amount : UInt64}
    (r : Request p sp s tx row script data amt dst cache i body input code amount x) :
    Served p (library p) (Returned sp dst (witnessV0Body code amount body i x).bytes s) s := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp r.operands.signed
  have small := r.inputCount
  have done := framed_changes s.mem sp s.fsBase s.regs
  have held := framed_kept s.mem sp s.fsBase s.regs
  obtain ⟨user, s1, path1, pc1, top1, tls1, mem1, a3, a9, a14, a15, a2⟩ := r.enter
  have env1 := r.env.trace path1
  rw [← mem1] at done held
  have in0 : Within [(0#64, 792)] := by decide
  have ops := r.operands.after done in0
  have out32 := r.operands.header.field 32 8 (by decide)
  have out24 := r.operands.header.field 24 8 (by decide)
  have kind := held.hashType.trans r.typeArg
  have d1 := path1.direction.trans r.direction
  have pt : Point sp s.fsBase s1.mem [] s1.regs 1296#64 s1 :=
    ⟨pc1, top1, fun _ _ => rfl, tls1, d1, Changes.refl⟩
  obtain ⟨-, s2, path2, pc2, top2, tls2, live2, mem2⟩ :=
    clearSite pt env1 (fun none => r.cached.some (a2.symm.trans none))
  have anyone := live2.anyone
  have partly := live2.partly
  rw [type_load kind] at anyone partly
  obtain ⟨blanked, z1, z2, z3⟩ := blank_spec s1.mem sp
  rw [← mem2] at blanked z1 z2 z3
  have route : Route p sp s1.mem s2.regs cache tx x i body := {
    env := env1
    top := top2
    rdx := live2.cache.trans a2
    part := partly
    index := live2.index.trans a14
    holds := live2.tx.trans a15
    kind := kind
    cached := r.cached.after done in0
    header := r.operands.header
    gap := by rw [out32.keep done in0, out24.keep done in0]; exact r.outputGap
    count := r.outputCount
    small := by omega }
  refine .code (path1.trans path2) (route.primed (fs := s.fsBase) anyone
    ⟨pc2, fun _ _ => rfl, tls2, path2.direction.trans d1, blanked, ⟨z1, z2, z3⟩⟩
    (fun out single at_ => ?_) fun s3 h3 => ?_)
  · obtain ⟨row, data, eq, rec⟩ := r.output out single at_
    exact ⟨row, data, by rw [out24.keep done in0]; exact eq, rec.after done in0⟩
  refine h3.digest env1 ops kind (held.dest.trans r.destArg) (live2.script.trans a3)
    (live2.amount.trans a9) (live2.index.trans a14) (live2.tx.trans a15) r.write r.dest
    fun v pc top tls df change digest => ?_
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
  have guard : readLE v.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
    (change.read (away r.apart.2 (r.tls.2.clear sound))).trans (r.tls.keep done in0)
  have link : readLE v.mem (sp + 792#64) 8 = readLE s.mem (sp + 792#64) 8 :=
    (change.read (away r.apart.1 (clearSpot sp _ _ (by decide)))).trans
      (done.read (clearSpot sp _ _ (by decide)))
  have rest := held.after change fun q mem =>
    away (r.dest.2.clear (os := slots) (by decide) (sp + q.1, q.2)
      (List.mem_map.mpr ⟨q, mem, rfl⟩)).flip
      (clearSpot sp q.1 q.2 ((by decide : ∀ q ∈ slots, ∀ r ∈ selecting ++ writing, ∀ i : Fin q.2,
        r.2 ≤ (q.1 + BitVec.ofNat 64 i.val - r.1).toNat) q mem))
  obtain ⟨c, g, f, mem, seg⟩ := v
  obtain rfl : c = here + 1107 := pc
  obtain rfl : seg = s.fsBase := tls
  replace guard : readLE mem (s.fsBase + 40) 8 = readLE s.mem (s.fsBase + 40) 8 := guard
  rw [← guard] at rest
  have near : UserSpan p.readable sp 800 := by simpa using r.stack.field 0 800 (by decide)
  obtain ⟨u, path, e1, e2, e3, e4, e5, e6⟩ :=
    finish (f := f) rest env3 top near r.tls.1 link r.link
  refine .code path (.done ⟨?_, ?_, e5.trans r.destArg, e6, e3,
    path.direction.trans df, ?_, ?_⟩)
  · rw [r.top]
    exact e1
  · rw [r.top, BitVec.add_assoc]
    exact e4
  · rw [e2, digest, witnessV0Body, ite_eq_left lt]
    rfl
  · rw [e2]
    have first := spots_block (rs := []) (os := [(0#64, 792)]) done in0
    refine (first.mono (by simp)).trans (spots_block (rs := [(dst, 32)]) change sound)

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
