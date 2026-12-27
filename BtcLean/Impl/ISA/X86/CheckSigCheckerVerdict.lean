import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.X86.CheckSigBody
import BtcLean.Impl.ISA.X86.CheckSigCheckerVector

/-!
  # The verdict of the x86-64 ECDSA checker

  The checker calls the digest function and the public key verifier. It
  frees the signature copy and returns the verdict.

  Checked claims:
  * The digest function receives the script object of the caller and the
    hash type byte.
  * The verification receives the key, the digest and the shorter signature.
  * The two calls are stated conditions.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp back guard checker version script a : Word}
  {table tx index cache data slot : Word} {mine news rs os : List (Word × Nat)} {k need cap : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop} {key body digest code : List UInt8}
  {last : UInt8} {ok : Bool}

/-- The condition on the digest call. The callee writes `digest` to the
frame of the checker. It may use the stack below the arguments and `need`
storage requests. -/
def DigestCall (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (k need : Nat)
    (fs sp script tx index amount version cache : Word) (mine : List (Word × Nat))
    (data : Word) (cap : Nat) (code : List UInt8) (last : UInt8) (digest : List UInt8) : Prop :=
  ∀ u m b (q : Nat → Word),
    Calling (sp - 16#64) fs q m coreAMD64SignatureHashBase (checkRule + 393) u →
    u.directionFlag = false → u.regs 7 = sp + 48#64 → u.regs 6 = script → u.regs 2 = tx →
    u.regs 1 = index → u.regs 8 = last.toBitVec.zeroExtend 64 → u.regs 9 = amount →
    readLE u.mem (sp + 18446744073709551600#64) 8 = version →
    readLE u.mem (sp + 18446744073709551608#64) 8 = cache →
    HeapWork H S base u.mem (b :: mine) (k + need) → HeapScript u.mem script data cap code →
    (∀ v, CallSite (sp - 16#64) fs q (checkRule + 393) v →
      ShaReply.argument v.mem (sp + 48#64) 32 = digest →
      H.Keeps [(sp - 61440#64, 61440), (sp + 48#64, 32)] u.mem v.mem →
      HeapWork H S base v.mem (b :: mine) k → Served p lib post v) →
    Served p lib post u

/-- The checker after the digest call. -/
structure Digested (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (k : Nat)
    (fs sp checker a : Word) (mine : List (Word × Nat)) (key digest body : List UInt8) (u : State) :
    Prop where
  /-- The digest function has returned. -/
  pc : u.pc = checkRule + 393
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- Two arguments of the digest function are still on the stack. -/
  top : u.regs 4 = sp - 16#64
  /-- RBP is the frame pointer. -/
  bp : u.regs 5 = sp + 208#64
  /-- RBX is the checker. -/
  this : u.regs 3 = checker
  /-- R12 is the digest. -/
  digestAt : u.regs 12 = sp + 48#64
  /-- R13 is the vector. -/
  vecAt : u.regs 13 = sp + 16#64
  /-- R15 is the key. -/
  keyAt : u.regs 15 = sp + 80#64
  /-- The bytes of the key. -/
  keyBytes : ShaReply.argument u.mem (sp + 80#64) (word key.length) = key
  /-- The bytes of the digest. -/
  dig : ShaReply.argument u.mem (sp + 48#64) 32 = digest
  /-- The vector with the signature. -/
  vec : Shortened sp a body u.mem
  /-- The storage in use. The copy of the signature is a block. -/
  work : HeapWork H S base u.mem ((a, body.length + 1) :: mine) k

/-- The condition on the verification. It may use the stack below the frame of
the checker and bytes that no caller relies on. -/
def VerifyCall (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (k : Nat) (fs sp checker : Word) (mine : List (Word × Nat))
    (key digest body : List UInt8) (ok : Bool) : Prop :=
  ∀ u a, Digested H S base k fs sp checker a mine key digest body u →
    (∀ v, CallSite sp fs u.regs (checkRule + 432) v →
      (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
      H.Quiet [(sp - 61440#64, 61440)] u.mem v.mem → Served p lib post v) →
    Served p lib post u

/-- The condition of a caller on the return of the checker. -/
def Judged (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (k : Nat) (fs sp back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (ok : Bool) : Prop :=
  ∀ v, CallSite (sp + 224#64) fs g back v →
    (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
    H.Keeps [checkRange sp] start v.mem → HeapWork H S base v.mem mine k → Served p lib post v

/-- The epilogue after all storage has been given back. -/
theorem finish (ses : Session p H lib S base fs) (frame : StackFrame S 61440 224 sp)
    (work : HeapWork H S base u.mem mine k) (trail : HeapTrail H [checkRange sp] start u.mem news)
    (saved : Slots u.mem sp (checkSaved g (readLE base (fs + 40#64) 8) back))
    (user : back.toNat < 2 ^ 47)
    (pc : u.pc = checkRule + 461) (tls : u.fsBase = fs) (bp : u.regs 5 = sp + 208#64)
    (df : u.directionFlag = false)
    (bit : (u.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0))
    (next : Judged p H lib post S base start k fs sp back g mine ok) : Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, v, path, pc1, top1, kept1, tls1, mem1, zero1⟩ := checkerLeave (f := f0)
    (ses.code work) (frame.room ses (by decide)) bp ses.tls (ses.canary work) saved user
  refine .code path (next v ⟨pc1, top1, kept1, tls1, path.direction.trans df⟩ (zero1 ▸ bit) ?_ ?_)
  · rw [mem1]; exact trail.keeps
  · rw [mem1]; exact work

/-- The vector survives a step that misses its fields and its block. -/
theorem Shortened.keeps (h : Shortened sp a body m) (frame : StackFrame S 61440 224 sp)
    (work : HeapWork H S base m ((a, body.length + 1) :: mine) k) (short : body.length < 520)
    (keep : H.Keeps rs m heap) (one : ∀ r ∈ rs, Apart r (sp + 16#64, 24))
    (two : ∀ r ∈ rs, Apart r (a, body.length + 1)) : Shortened sp a body heap := by
  have field (o : Word) (fit : (o - 16#64).toNat + 8 ≤ 24)
      (fit2 : (o + BitVec.ofNat 64 61440).toNat + 8 ≤ 61664) :
      readLE heap (sp + o) 8 = readLE m (sp + o) 8 :=
    keep.read (work.owned (r := (sp + o, 8)) ⟨S, by simp, frame.slot o 8 fit2⟩)
      (Clear.apart (r := (sp + o, 8)) fun r mem => (one r mem).mono_right (.offsets fit))
  have value : (word body.length).toNat = body.length := Counts.value (by omega)
  refine ⟨h.some, (field 16 (by decide) (by decide)).trans h.first,
    (field 24 (by decide) (by decide)).trans h.last,
    (field 32 (by decide) (by decide)).trans h.stop, (keep.argument ?_ ?_).trans h.body⟩
  · rw [value]
    exact work.owned (r := (a, body.length))
      ⟨(a, body.length + 1), by simp, .head (by omega)⟩
  · rw [value]
    exact Clear.apart (r := (a, body.length)) fun r mem => (two r mem).mono_right (.head (by omega))

/-- Steps that keep to free slots preserve the record and the vector. -/
theorem CheckMemory.step {j : Nat}
    (h : CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (short : body.length < 520)
    (vec : Shortened sp a body m) (keep : H.Keeps (spots sp os) m heap)
    (work : HeapWork H S base heap ((a, body.length + 1) :: mine) j)
    (free : ∀ o ∈ os, FreeSlot o ∧ o.2 ≤ (16#64 - o.1).toNat ∧ (16#64 - o.1).toNat + 24 ≤ 2 ^ 64) :
    CheckMemory H S base start mine [(a, body.length + 1)] j g sp guard back key heap ∧
      Shortened sp a body heap := by
  have gap (z : Word) (n : Nat)
      (each : ∀ o ∈ os, o.2 ≤ (z - o.1).toNat ∧ (z - o.1).toNat + n ≤ 2 ^ 64) :
      ∀ r ∈ spots sp os, Apart r (sp + z, n) := fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact offsets_apart (each o own).1 (each o own).2
  obtain ⟨saved, copy⟩ := h.held frame small keep
    (Clear.apart (r := (sp + 80#64, 65)) (gap _ _ fun o mem =>
      ⟨(free o mem).1.2.1.2, (free o mem).1.2.1.1⟩))
    (Clear.apart (r := (sp + 152#64, 72)) (gap _ _ fun o mem =>
      ⟨(free o mem).1.2.2.2, (free o mem).1.2.2.1⟩))
  refine ⟨⟨work, h.trail.next keep fun r mem => ?_, saved, copy⟩,
    vec.keeps frame h.work short keep (gap _ _ fun o mem => (free o mem).2) fun r mem => ?_⟩
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, by simp, checkRange_slot o.1 o.2 (free o own).1.1⟩
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ((h.work.away _ (by simp)).mono_right (frame.slot o.1 o.2 (free o own).1.1)).symm

/-- The same for stores to free slots. -/
theorem CheckMemory.touch
    (h : CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (short : body.length < 520)
    (vec : Shortened sp a body m) (keep : Changes (spots sp os) m heap)
    (free : ∀ o ∈ os, FreeSlot o ∧ o.2 ≤ (16#64 - o.1).toNat ∧ (16#64 - o.1).toNat + 24 ≤ 2 ^ 64) :
    CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key heap ∧
      Shortened sp a body heap :=
  h.step frame small short vec
    (.changes keep (frame.owned h.work fun o mem => (free o mem).1.1))
    (frame.changes h.work keep fun o mem => (free o mem).1.1) free

/-- The stack below the checker as an offset range. -/
private theorem below_eq (sp : Word) : (sp - 61440#64, 61440) =
    ((sp + 18446744073709490176#64, 61440) : Word × Nat) := by
  rw [BitVec.sub_eq_add_neg]
  rfl

/-- From the prepared signature to the return. -/
theorem judge (ses : Session p H lib S base fs) (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [(a, body.length + 1)] (k + need) g sp
      (readLE base (fs + 40#64) 8) back key u.mem)
    (vec : Shortened sp a body u.mem) (small : key.length ≤ 65) (short : body.length < 520)
    (object : CheckerObject p H S base checker table tx index cache)
    (site : CallSite sp fs (checking sp checker version script slot) (checkRule + 349) u)
    (eight : u.regs 8 = last.toBitVec.zeroExtend 64) (user : back.toNat < 2 ^ 47)
    (code_ : ∀ m, H.Keeps [checkRange sp] start m → HeapScript m script data cap code)
    (hash : DigestCall p H lib post S base k need fs sp script tx index (checker + 24#64) version
      cache mine data cap code last digest)
    (verify : VerifyCall p H lib post S base k fs sp checker mine key digest body ok)
    (next : Judged p H lib post S base start k fs sp back g mine ok) : Served p lib post u := by
  have room := frame.room ses (by decide)
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, tls, df⟩ := site
  dsimp only at *
  subst tls
  have r3 : r0 3 = checker := kept 3 (by simp [calleeSaved])
  obtain ⟨-, u1, path1, heap1, call1, keep1, ver1, cache1, d7, d6, d2, d1, d8, d9⟩ :=
    askDigest (f := f0) (ses.code h.work) room top (kept 5 (by simp [calleeSaved])) r3 object.read
  have df1 := path1.direction.trans df
  have low : sp - 16#64 - 8 = sp + 18446744073709551592#64 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have mem1 := call1.mem
  rw [low] at mem1
  have wide : Changes (spots sp [(18446744073709551592#64, 24)]) m0 u1.mem := by
    rw [mem1]
    exact (StackBlock.spots_cover keep1 (by simp)).trans (StackBlock.spotStore
      (r := (18446744073709551592#64, 24)) List.mem_cons_self (by decide) _ _)
  obtain ⟨h1, vec1⟩ := h.touch frame small short vec wide
    (List.forall_mem_singleton.mpr (by decide))
  have field (o n : Nat) (fit : o + n ≤ 40) := object.field h.work o n fit
  have ver2 : readLE u1.mem (sp + 18446744073709551600#64) 8 = version := by
    rw [mem1, StackReads.skip _ _ (by decide), ver1]
    exact kept 13 (by simp [calleeSaved])
  have cache2 : readLE u1.mem (sp + 18446744073709551608#64) 8 = cache := by
    rw [mem1, StackReads.skip _ _ (by decide), cache1]
    exact (field 32 8 (by decide)).trans object.cache
  refine .code path1 (hash u1 _ _ _ call1 df1 d7 (d6.trans (kept 14 (by simp [calleeSaved])))
    (d2.trans ((field 8 8 (by decide)).trans object.tx))
    (d1.trans ((field 20 4 (by decide)).trans object.index)) (d8.trans eight) d9 ver2 cache2
    h1.work (code_ _ h1.trail.keeps) fun u2 site2 digest2 keep2 work2 => ?_)
  obtain ⟨h2, vec2⟩ := h1.step (os := [(18446744073709490176#64, 61440), (48#64, 32)]) frame small
    short vec1 (by rw [below_eq] at keep2; exact keep2) work2
    (by simp only [List.forall_mem_cons]; exact ⟨by decide, by decide, by simp⟩)
  have same (j : Nat) (mem : j ∈ calleeSaved) (no : j ≠ 12) (no2 : j ≠ 13) :
      u2.regs j = r0 j := by
    rw [site2.kept j mem, put_apply, ite_eq_right no2, put_apply, ite_eq_right no]
  have bp2 : u2.regs 5 = sp + 208#64 :=
    (same 5 (by simp [calleeSaved]) (by decide) (by decide)).trans (kept 5 (by simp [calleeSaved]))
  refine verify u2 a ⟨site2.pc, site2.tls, site2.direction, site2.top, bp2,
    (same 3 (by simp [calleeSaved]) (by decide) (by decide)).trans r3,
    site2.kept 12 (by simp [calleeSaved]), site2.kept 13 (by simp [calleeSaved]),
    (same 15 (by simp [calleeSaved]) (by decide) (by decide)).trans
      (kept 15 (by simp [calleeSaved])), h2.key, digest2, vec2, h2.work⟩
    fun u4 site4 bit4 keep4 => ?_
  have work4 := h2.work.quiet keep4 fun r mem => List.mem_singleton.mp mem ▸
    (Part.head (by decide : 61440 ≤ 61440 + 224)).trans frame.inside
  obtain ⟨h4, vec4⟩ := h2.step (os := [(18446744073709490176#64, 61440)]) frame small
    short vec2 (by have := keep4.keeps; rw [below_eq] at this; exact this) work4
    (List.forall_mem_singleton.mpr (by decide))
  have linked4 := ses.code h4.work
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := u4
  obtain ⟨rfl, top4, kept4, tls4, df4⟩ := site4
  dsimp only at *
  subst tls4
  have bp4 : r4 5 = sp + 208#64 := (kept4 5 (by simp [calleeSaved])).trans bp2
  obtain ⟨-, u5, path5, heap5, q5, call5, bp5, keep5, b7, b6, verdict5⟩ := dropCopy (f := f4)
    (fs := fs4) linked4 room top4 bp4 vec4.first vec4.stop vec4.some
  have link5 : Changes (spots sp [(18446744073709551608#64, 24)]) m4 u5.mem :=
    call5.changes (StackBlock.spots_cover keep5 (by simp)) ⟨_, List.mem_cons_self, by decide⟩
  obtain ⟨h5, -⟩ := h4.touch frame small short vec4 link5
    (List.forall_mem_singleton.mpr (by decide))
  refine .code path5 (destroyBlock ses frame (by decide) (by decide) call5
    (path5.direction.trans df4) (by decide) h5.work (by omega) h5.trail
    ⟨_, by simp, callRange_part⟩ ⟨_, by simp, .refl⟩ b7 b6 fun u6 site6 keep6 work6 trail6 => ?_)
  have clear (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61664)
      (far : 4096 ≤ (o - 18446744073709547512#64).toNat ∧
        (o - 18446744073709547512#64).toNat + n ≤ 2 ^ 64) :
      Clear [(a, body.length + 1), callRange sp] (sp + o) n := by
    refine Clear.apart (r := (sp + o, n)) fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (h5.work.away _ (by simp)).mono_right (frame.slot o n fit)
    · exact offsets_apart far.1 far.2
  obtain ⟨saved6, -⟩ := h5.held frame small keep6 (clear _ _ (by decide) (by decide))
    (clear _ _ (by decide) (by decide))
  have verdict6 : u6.mem (sp + 7#64) = u5.mem (sp + 7#64) := by
    have own := h5.work.owned (r := (sp + 7#64, 1)) ⟨S, by simp, frame.slot 7 1 (by decide)⟩ 0
      (by simp)
    have gap := clear 7 1 (by decide) (by decide)
    rw [show sp + 7#64 + word 0 = sp + 7#64 from BitVec.add_zero _] at own
    refine (keep6 _ own fun r mem => ?_).1
    simpa using gap r mem 0 (by simp)
  have linked6 := ses.code work6
  obtain ⟨pc6, r6, f6, m6, fs6⟩ := u6
  obtain ⟨rfl, top6, kept6, tls6, df6⟩ := site6
  dsimp only at *
  subst tls6
  obtain ⟨-, u7, path7, pc7, tls7, mem7, top7, bp7, bit7⟩ := reloadVerdict (f := f6)
    (fs := fs6) linked6 room top6 ((kept6 5 (by simp [calleeSaved])).trans bp5)
  refine .code path7 (finish ses frame (mem7 ▸ work6) (mem7 ▸ trail6) (mem7 ▸ saved6) user pc7 tls7
    bp7 (path7.direction.trans df6) ?_ next)
  rw [bit7, verdict6, verdict5, bit4]

end BtcLean.Impl.ISA.X86.CheckSig
