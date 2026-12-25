import BtcLean.Impl.ISA.X86.FrameSha
import BtcLean.Impl.ISA.X86.WitnessProgramCopy
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode

/-!
  # The hash of the witness script in VerifyWitnessProgram on x86-64

  Checked claims:
  * The script moves into its object and is hashed there.
  * The next step depends on whether the hash is the program.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs src q : Word} {C : ProgramCall}
  {mine os : List (Word × Nat)} {k n cap : Nat} {u : State}
  {post : State → Prop} {code : List UInt8} {vals : List (Word × Nat × Word)}

/-- The registers of the body while the script is hashed. -/
structure DigestSite (C : ProgramCall) (fs src : Word) (n : Nat) (pc : Word) (u : State) : Prop
    where
  /-- The registers of the body. -/
  site : ProgramSite C fs pc u
  /-- The number of witness items. -/
  count : u.regs 12 = word n
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src

/-- The slots of the hash functions, the digest and the context avoid the
variables. -/
private theorem digest_apart : ∀ o ∈ [((18446744073709547512#64 : Word), 4096),
    (18446744073709551608#64, 8), (112#64, 32), (144#64, 32), (304#64, 104)],
    ∀ z ∈ cellSlots C.building, SlotsApart o z := by
  simp only [ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The script object survives stores to other slots of the frame. -/
theorem FrameState.keepScript
    (h : FrameState H S base start programShape C.sp C.rest mine k m vals (scriptBlocks q cap))
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (script : HeapScript m (C.sp + 112#64) q cap code) (keep : Changes (spots C.sp os) m heap)
    (fit : programShape.Fits os) (gap : ∀ o ∈ os, SlotsApart o (112#64, 32)) :
    HeapScript heap (C.sp + 112#64) q cap code := by
  have object : Clear (spots C.sp os) (C.sp + 112#64) 32 :=
    Clear.apart (r := (C.sp + 112#64, 32)) fun r mem => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact (gap o own).spots (s := (112#64, 32))
  refine script.after keep object ?_
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact fun r mem i lt => object r mem i (by omega)
  · refine Clear.apart (r := (q, code.length)) fun r mem => ?_
    exact (h.away (fixed.stacked fit r mem) (q, cap) (by simp [scriptBlocks_some some])).mono_right
      (.head block.fits)

/-- The bytes of the script lie apart from any other slot. -/
theorem FrameState.scriptAway
    (h : FrameState H S base start programShape C.sp C.rest mine k m vals (scriptBlocks q cap))
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (script : HeapScript m (C.sp + 112#64) q cap code) {o : Word × Nat}
    (fit : programShape.Fits [o]) (gap : SlotsApart o (112#64, 32)) :
    Apart (C.sp + o.1, o.2) (q, code.length) := by
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact (gap.spots (s := (112#64, 32))).mono_right (.head (by omega))
  · exact (h.away (fixed.stacked fit _ (by simp [spots])) (q, cap)
      (by simp [scriptBlocks_some some])).mono_right (.head block.fits)

/-- The slots that the hash functions may change. -/
private def digestSlots : List (Word × Nat) :=
  [(18446744073709547512#64, 4096), (144#64, 32), (304#64, 104)]

/-- A call of a hash function keeps the script and the variables. -/
private theorem digestService {s : CoreSha.Service} {back : Word} {g : Nat → Word}
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.building
      (scriptBlocks q cap))
    (script : HeapScript m (C.sp + 112#64) q cap code)
    (call : Calling C.sp fs g m s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = C.sp + 304#64)
    (needs : HeapScript u.mem (C.sp + 112#64) q cap code → s.needs p u)
    (out : ∀ r ∈ s.writes u, r ∈ spots C.sp digestSlots)
    (next : ∀ v, CallSite C.sp fs g back v → s.effect u v →
      HeapScript u.mem (C.sp + 112#64) q cap code → HeapScript v.mem (C.sp + 112#64) q cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have script1 := FrameState.keepScript h fixed script (callChanges call) (by decide) (by decide)
  have h1 := h.call fixed building_clear call
  refine h1.sha (o := 304#64) cover fixed call df user obj (by decide) (by decide) (needs script1)
    fun v site keep effect => ?_
  have keep : Changes ([] ++ spots C.sp digestSlots) u.mem v.mem :=
    keep.parts fun r mem => ⟨r, out r mem, .refl⟩
  exact next v site effect script1
    (FrameState.keepScript h1 fixed script1 keep (by decide) (by decide))
    (h1.store (rs := []) fixed keep (by simp) (by decide)
      (fun o mem => digest_apart o (by simp [digestSlots] at mem ⊢; tauto)) building_clear.fits)

/-- The first range that a hash function may change. -/
private theorem lowest {pc back : Word} {g : Nat → Word} (call : Calling C.sp fs g m pc back u) :
    (u.regs 4 - 4096, 4096) = (C.sp + 18446744073709547512#64, 4096) := by
  rw [sha_below call]

/-- The hash context survives the call itself. -/
private theorem contextCall {pc back : Word} {g : Nat → Word} {bytes : List UInt8}
    (call : Calling C.sp fs g m pc back u) (ctx : Core.Sha.Buffered m (C.sp + 304#64) bytes) :
    Core.Sha.Buffered u.mem (C.sp + 304#64) bytes :=
  ctx.changes (callChanges call) (.single (SlotsApart.spots (r := (18446744073709551608#64, 8))
    (s := (304#64, 104)) (by decide)).reads)

/-- The copy moves into its object and the hash context is set up. -/
private theorem digestBegin (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (at_ : CopyDone C fs src n u)
    (temp : HeapScript u.mem (C.sp + 144#64) q cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (next : ∀ v d, DigestSite C fs src n (programEntry + 840) v → v.regs 15 = C.sp + 304#64 →
      HeapScript v.mem (C.sp + 112#64) d cap code → Core.Sha.Buffered v.mem (C.sp + 304#64) [] →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building
        (scriptBlocks d cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨⟨pc, tls, df, top, frame⟩, count, status, items⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, done, call, ctx, keep, taken, all⟩ := itemMove (f := f) (fs := fsV)
    linked fixed.room top frame
  have dfT := path.direction.trans df
  refine .code path ?_
  have gone {o : Word × Nat} (fit : programShape.Fits [o]) (some : 28 < cap) :
      Apart (C.sp + o.1, o.2) (q, code.length) := by
    rcases temp.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact (h.away (fixed.stacked fit _ (by simp [spots])) (q, cap)
        (by simp [scriptBlocks_some some])).mono_right (.head block.fits)
  have script := temp.taken taken all keep (SlotsApart.spots (r := (112#64, 32))
    (s := (144#64, 32)) (by decide)) fun some =>
      ⟨gone (o := (112#64, 32)) (by decide) some, gone (o := (144#64, 32)) (by decide) some⟩
  have h1 := (h.forget (news := C.building) fun v mem => List.mem_cons_of_mem _ mem).store
    (rs := []) (os := [(112#64, 32), (144#64, 32)]) fixed keep (by simp) (by decide)
    (fun o mem => digest_apart o (by simp at mem ⊢; tauto)) building_clear.fits
  rw [← scriptBlocks_moved (C.sp + 112#64)] at h1
  refine digestService (s := .construct) fixed cover h1 script call dfT (by decide) ctx
    (fun _ => trivial) (fun r mem => ?_) fun v at_ effect _ script2 h2 => ?_
  · simp only [CoreSha.Service.writes, lowest call, ctx, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [digestSlots, spots]
  obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := at_
  rw [calleeSaved_all] at kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨-, k5, k12, k13, k14, k15⟩ := kept
  exact next v _ ⟨⟨pcV, tlsV, dfV, topV, k5.trans frame⟩, k12.trans count, k13.trans status,
    k14.trans items⟩ k15 script2 (ctx ▸ effect) h2

/-- The hash takes in the script. -/
private theorem digestAbsorb (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p))
    (at_ : DigestSite C fs src n (programEntry + 840) u) (r15 : u.regs 15 = C.sp + 304#64)
    (script : HeapScript u.mem (C.sp + 112#64) q cap code)
    (ctx : Core.Sha.Buffered u.mem (C.sp + 304#64) [])
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building
      (scriptBlocks q cap))
    (next : ∀ v, DigestSite C fs src n (programEntry + 876) v → v.regs 0 = C.sp + 304#64 →
      HeapScript v.mem (C.sp + 112#64) q cap code → Core.Sha.Buffered v.mem (C.sp + 304#64) code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have small := script.short
  have size : readLE u.mem (C.sp + 140#64) 4 = word (sizeField cap code.length) := by
    have := script.field
    rwa [BitVec.add_assoc] at this
  have inline : cap = 0 → code.length ≤ 28 := fun none => by
    rcases script.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
  have ptr : cap ≠ 0 → readLE u.mem (C.sp + 112#64) 8 = q := fun some => by
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have from_ : (if cap = 0 then C.sp + 112#64 else q) = q := by
    split
    · rcases script.form with ⟨-, same, -⟩ | ⟨some, -⟩
      · exact same.symm
      · omega
    · rfl
  have read : UserSpan p.readable q code.length := by
    rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
    · have object := fixed.stacked (os := [(112#64, 32)]) (by decide) (C.sp + 112#64, 32)
        (by simp [spots])
      exact fixed.ses.readable h.work (r := (C.sp + 112#64, code.length)) ⟨S,
        List.mem_cons_self, Part.trans (.head (by omega)) object⟩ (by dsimp only; omega)
    · exact fixed.ses.readable h.work (r := (q, code.length)) ⟨(q, cap), List.mem_cons_of_mem _
        (List.mem_append_left _ (by simp [scriptBlocks_some some])), .head block.fits⟩
        (by dsimp only; omega)
  have away {o : Word × Nat} (fit : programShape.Fits [o]) (gap : SlotsApart o (112#64, 32)) :=
    FrameState.scriptAway h fixed script fit gap
  obtain ⟨⟨pc, tls, df, top, frame⟩, count, status, items⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, obj, r6, r2⟩ := digestWrite (f := f) (fs := fsV) linked fixed.room top
    frame r15 size inline small ptr
  rw [from_] at r6
  have value : (word code.length).toNat = code.length := Counts.value (by omega)
  refine .code path ?_
  refine digestService (s := .write) fixed cover h script call (path.direction.trans df)
    (by decide) obj (fun _ => ?_) (fun r mem => ?_) fun v at_ effect script1 script2 h2 => ?_
  · refine ⟨r6 ▸ r2 ▸ value.symm ▸ read, ?_, ?_⟩
    · rw [obj, r6, r2, value]
      exact (away (o := (304#64, 104)) (by decide) (by decide)).reads
    · rw [r6, r2, value, CoreSha.Below, sha_below call]
      exact (away (o := shaSlots) (by decide) (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest call, obj, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [digestSlots, spots]
  obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := at_
  rw [calleeSaved_all] at kept
  obtain ⟨-, k5, k12, k13, k14, -⟩ := kept
  obtain ⟨absorbed, r0⟩ := effect
  rw [obj, r6, r2, script1.bytes] at absorbed
  exact next v ⟨⟨pcV, tlsV, dfV, topV, k5.trans frame⟩, k12.trans count, k13.trans status,
    k14.trans items⟩ (r0.trans obj) script2 (absorbed [] (contextCall call ctx) (by
      simp only [List.length_nil]
      omega)) h2

/-- The digest is written into the frame. -/
private theorem digestEnd (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p))
    (at_ : DigestSite C fs src n (programEntry + 876) u) (r0 : u.regs 0 = C.sp + 304#64)
    (script : HeapScript u.mem (C.sp + 112#64) q cap code)
    (ctx : Core.Sha.Buffered u.mem (C.sp + 304#64) code)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building
      (scriptBlocks q cap))
    (next : ∀ v, DigestSite C fs src n (programEntry + 891) v →
      HeapScript v.mem (C.sp + 112#64) q cap code →
      ShaReply.argument v.mem (C.sp + 144#64) 32 = Sha256.sha256 code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨⟨pc, tls, df, top, frame⟩, count, status, items⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, obj, r6⟩ := digestFinish (f := f) (fs := fsV) linked fixed.room top
    frame r0
  refine .code path ?_
  refine digestService (s := .finalize) fixed cover h script call (path.direction.trans df)
    (by decide) obj (fun _ => ?_) (fun r mem => ?_) fun v at_ effect _ script2 h2 => ?_
  · refine ⟨r6 ▸ fixed.room.store _ _ (by decide), ?_, ?_⟩
    · rw [obj, r6]
      exact (SlotsApart.spots (r := (304#64, 104)) (s := (144#64, 32)) (by decide)).reads
    · rw [r6, CoreSha.Below, sha_below call]
      exact (SlotsApart.spots (r := shaSlots) (s := (144#64, 32)) (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest call, obj, r6, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [digestSlots, spots]
  obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := at_
  rw [calleeSaved_all] at kept
  obtain ⟨-, k5, k12, k13, k14, -⟩ := kept
  have digest := effect code (obj ▸ contextCall call ctx)
  rw [r6] at digest
  exact next v ⟨⟨pcV, tlsV, dfV, topV, k5.trans frame⟩, k12.trans count, k13.trans status,
    k14.trans items⟩ script2 digest h2

/-- The script is hashed, and the hash is compared with the program. -/
theorem programDigest (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (size : C.hash.length = 32)
    (at_ : CopyDone C fs src n u) (temp : HeapScript u.mem (C.sp + 144#64) q cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (next : ∀ v d, DigestSite C fs src n (if Sha256.sha256 code = C.hash then programEntry + 954
        else programEntry + 1040) v → HeapScript v.mem (C.sp + 112#64) d cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building
        (scriptBlocks d cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  refine digestBegin world cover at_ temp h fun v d at_ r15 script ctx h =>
    digestAbsorb world cover at_ r15 script ctx h fun v at_ r0 script ctx h =>
      digestEnd world cover at_ r0 script ctx h fun v at_ script digest h => ?_
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have input := world.program.now trail
  have program := input.data
  have can := input.readData
  rw [size] at program can
  obtain ⟨⟨pc, tls, df, top, frame⟩, count, status, items⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, regs, memT⟩ := digestCompare (f := f) (fs := fsV) linked fixed.room
    frame (h.cells _ List.mem_cons_self) (input.read.head 8 (by decide)) input.first can
  rw [digest, show ShaReply.argument m C.data 32 = C.hash from program] at pcT
  exact .code path (next t d ⟨⟨pcT, tlsT, path.direction.trans df,
    (regs 4 (by decide) (by decide) (by decide)).trans top,
    (regs 5 (by decide) (by decide) (by decide)).trans frame⟩,
    (regs 12 (by decide) (by decide) (by decide)).trans count,
    (regs 13 (by decide) (by decide) (by decide)).trans status,
    (regs 14 (by decide) (by decide) (by decide)).trans items⟩ (memT ▸ script) (memT ▸ h))

end BtcLean.Impl.ISA.X86.Witness
