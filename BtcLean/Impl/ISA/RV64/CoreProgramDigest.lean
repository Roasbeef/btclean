import BtcLean.Impl.ISA.RV64.CoreProgramCopy
import BtcLean.Impl.ISA.RV64.CoreProgramDigestCode

/-!
  # The hash of the witness script on RV64

  The copy moves into the object of the script. Core hashes the script with
  its own SHA-256 functions and compares the digest with the program.

  Checked claims:
  * The digest is the SHA-256 hash of the script.
  * The answer of memcmp says if it is the program of the output.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {src q back : Word} {C : ProgramCall}
  {mine os : List (Word × Nat)} {k n cap : Nat} {u : State}
  {post : State → Prop} {code : List UInt8} {vals : List (Nat × Word)}

/-- The slots of the hash functions, the digest and the context avoid the
variables. -/
private theorem digest_apart : ∀ o ∈ [((18446744073709547520#64 : Word), 4096),
    (152#64, 32), (184#64, 32), (344#64, 104)], ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
  simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The script object survives stores to other slots of the frame. -/
private theorem scriptKept {vals : List (Word × Nat × Word)}
    (h : FrameState H S base start programShape C.sp C.rest mine k m vals (scriptBlocks q cap))
    (fixed : FrameFixed p H lib S base C.cell programShape C.sp C.rest)
    (script : HeapScript m (C.sp + 152#64) q cap code) (keep : Changes (spots C.sp os) m heap)
    (fit : programShape.Fits os) (gap : ∀ o ∈ os, SlotsApart o (152#64, 32)) :
    HeapScript heap (C.sp + 152#64) q cap code := by
  have object : Clear (spots C.sp os) (C.sp + 152#64) 32 :=
    Clear.apart (r := (C.sp + 152#64, 32)) fun r mem => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact (gap o own).spots (s := (152#64, 32))
  refine script.after keep object ?_
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact fun r mem i lt => object r mem i (by omega)
  · refine Clear.apart (r := (q, code.length)) fun r mem => ?_
    exact (h.away (fixed.stacked fit r mem) (q, cap) (by simp [scriptBlocks_some some])).mono_right
      (.head block.fits)

/-- The bytes of the script lie apart from any other slot. -/
private theorem scriptAway {vals : List (Word × Nat × Word)}
    (h : FrameState H S base start programShape C.sp C.rest mine k m vals (scriptBlocks q cap))
    (fixed : FrameFixed p H lib S base C.cell programShape C.sp C.rest)
    (script : HeapScript m (C.sp + 152#64) q cap code) {o : Word × Nat}
    (fit : programShape.Fits [o]) (gap : SlotsApart o (152#64, 32)) :
    Apart (C.sp + o.1, o.2) (q, code.length) := by
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact (gap.spots (s := (152#64, 32))).mono_right (.head (by omega))
  · exact (h.away (fixed.stacked fit _ (by simp [spots])) (q, cap)
      (by simp [scriptBlocks_some some])).mono_right (.head block.fits)

/-- The slots that the hash functions may change. -/
private def digestSlots : List (Word × Nat) :=
  [(18446744073709547520#64, 4096), (184#64, 32), (344#64, 104)]

/-- A call of a hash function keeps the script and the variables. -/
private theorem digestService {s : CoreSha.Service} (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks q cap))
    (script : HeapScript u.mem (C.sp + 152#64) q cap code)
    (pc : u.pc = s.base) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (regs : Regs vals u.regs) (own : ∀ v ∈ vals, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp))
    (top : u.regs 2 = C.sp) (needs : s.needs p u)
    (out : ∀ r ∈ s.writes u, r ∈ spots C.sp digestSlots)
    (next : ∀ v, VerifySite vals back v → s.effect u v →
      HeapScript v.mem (C.sp + 152#64) q cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  refine h.sha cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩ even needs
    fun v site keep effect => ?_
  have keep : Changes ([] ++ spots C.sp digestSlots) u.mem v.mem :=
    keep.parts fun r mem => ⟨r, out r mem, .refl⟩
  exact next v ⟨site.pc, returnRegs regs site own⟩ effect
    (scriptKept h fixed script keep (by decide) (by decide))
    (h.store (rs := []) fixed keep (by simp) (by decide)
      (fun o mem => digest_apart o (by simp [digestSlots] at mem ⊢; tauto)) program_clear.fits)

/-- The first range that a hash function may change. -/
private theorem lowest (top : u.regs 2 = C.sp) :
    (u.regs 2 - 4096, 4096) = (C.sp + 18446744073709547520#64, 4096) := by
  rw [call_below top]

/-- The hash context can be used by the hash functions. -/
private theorem receiver (fixed : FrameFixed p H lib S base C.cell programShape C.sp C.rest)
    (top : u.regs 2 = C.sp) (obj : u.regs 10 = C.sp + 344#64) : CoreSha.Receiver p u := by
  rw [CoreSha.Receiver, CoreSha.Below, call_below top, obj]
  exact ⟨fixed.room.even 344#64 8 (by decide), fixed.room.span 344#64 104 (by decide),
    fixed.room.own 344#64 104 (by decide), (SlotsApart.spots
      (r := (18446744073709547520#64, 4096)) (s := (344#64, 104)) (by decide)).reads⟩

/-- The copy moves into its object and the hash context is set up. -/
private theorem digestBegin (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (site : VerifySite (C.main src n) (programEntry + 530) u)
    (temp : HeapScript u.mem (C.sp + 184#64) q cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (next : ∀ v d, VerifySite (C.hashing src n 344#64) (programEntry + 566) v →
      HeapScript v.mem (C.sp + 152#64) d cap code → Core.Sha.Buffered v.mem (C.sp + 344#64) [] →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks d cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, link, ctx, regs, keep, done, taken, all⟩ := itemMove linked fixed.room regs
  refine .code path ?_
  have gone {o : Word × Nat} (fit : programShape.Fits [o]) (some : 28 < cap) :
      Apart (C.sp + o.1, o.2) (q, code.length) := by
    rcases temp.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact (h.away (fixed.stacked fit _ (by simp [spots])) (q, cap)
        (by simp [scriptBlocks_some some])).mono_right (.head block.fits)
  have script := temp.taken taken all keep (SlotsApart.spots (r := (152#64, 32))
    (s := (184#64, 32)) (by decide)) fun some =>
      ⟨gone (o := (152#64, 32)) (by decide) some, gone (o := (184#64, 32)) (by decide) some⟩
  have h1 := (h.forget (news := C.cells) fun v mem => List.mem_cons_of_mem _ mem).store
    (rs := []) (os := movedSlots) fixed keep (by simp) (by decide)
    (fun o mem => digest_apart o (by simp [movedSlots] at mem ⊢; tauto)) program_clear.fits
  rw [← scriptBlocks_moved (C.sp + 152#64)] at h1
  have top := (groundRegs (headRegs (headRegs regs))).1
  refine digestService (s := .construct) world cover h1 script pcT link (by decide) regs hashingOwn
    top ?_ (fun r mem => ?_) fun v site effect script2 h2 =>
      next v _ site script2 (ctx ▸ effect) h2
  · exact receiver fixed top ctx
  · simp only [CoreSha.Service.writes, lowest top, ctx, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [digestSlots, spots]

/-- The hash takes in the script. -/
private theorem digestAbsorb (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (site : VerifySite (C.hashing src n 344#64) (programEntry + 566) u)
    (script : HeapScript u.mem (C.sp + 152#64) q cap code) (small : code.length ≤ 32768)
    (ctx : Core.Sha.Buffered u.mem (C.sp + 344#64) [])
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks q cap))
    (next : ∀ v, VerifySite (C.main src n) (programEntry + 590) v →
      v.regs 10 = C.sp + 344#64 → HeapScript v.mem (C.sp + 152#64) q cap code →
      Core.Sha.Buffered v.mem (C.sp + 344#64) code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have inline : cap = 0 → code.length ≤ 28 := fun none => by
    rcases script.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
  have ptr : cap ≠ 0 → readLE u.mem (C.sp + 152#64) 8 = q := fun some => by
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have from_ : (if cap = 0 then C.sp + 152#64 else q) = q := by
    split
    · rcases script.form with ⟨-, same, -⟩ | ⟨some, -⟩
      · exact same.symm
      · omega
    · rfl
  have read : Span p.readable q code.length := by
    refine fixed.ses.readable h.work (r := (q, code.length)) ?_
    rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
    · have object := fixed.stacked (os := [(152#64, 32)]) (by decide) (C.sp + 152#64, 32)
        (by simp [spots])
      exact ⟨S, List.mem_cons_self, Part.trans (.head (by omega)) object⟩
    · exact ⟨(q, cap), List.mem_cons_of_mem _ (List.mem_append_left _ (by
        simp [scriptBlocks_some some])), .head block.fits⟩
  have away {o : Word × Nat} (fit : programShape.Fits [o]) (gap : SlotsApart o (152#64, 32)) :=
    scriptAway h fixed script fit gap
  have size := (fieldAt script small).1
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, link, obj, r11, r12, regs, same⟩ := digestWrite linked fixed.room regs size
    inline (by omega) ptr
  rw [from_] at r11
  have value : (word code.length).toNat = code.length := X86.Counts.value (by omega)
  have top := (groundRegs (headRegs regs)).1
  rw [← same] at h script ctx
  refine .code path ?_
  refine digestService (s := .write) world cover h script pcT link (by decide) regs mainOwn top
    ?_ (fun r mem => ?_) fun v site effect script2 h2 => ?_
  · refine ⟨receiver fixed top obj,
      r11 ▸ r12 ▸ value.symm ▸ read, ?_, ?_⟩
    · rw [obj, r11, r12, value]
      exact (away (o := (344#64, 104)) (by decide) (by decide)).reads
    · rw [r11, r12, value, CoreSha.Below, call_below top]
      exact (away (o := (18446744073709547520#64, 4096)) (by decide) (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest top, obj, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [digestSlots, spots]
  obtain ⟨absorbed, r10⟩ := effect
  rw [obj, r11, r12, script.bytes] at absorbed
  exact next v site (r10.trans obj) script2 (absorbed [] ctx (by
    simp only [List.length_nil]
    omega)) h2

/-- The digest is written into the frame. -/
private theorem digestEnd (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (site : VerifySite (C.main src n) (programEntry + 590) u) (r10 : u.regs 10 = C.sp + 344#64)
    (script : HeapScript u.mem (C.sp + 152#64) q cap code)
    (ctx : Core.Sha.Buffered u.mem (C.sp + 344#64) code)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks q cap))
    (next : ∀ v, VerifySite (C.hashing src n 184#64) (programEntry + 598) v →
      HeapScript v.mem (C.sp + 152#64) q cap code →
      ShaReply.argument v.mem (C.sp + 184#64) 32 = Sha256.sha256 code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, link, obj, r11, regs, same⟩ := digestFinish linked regs r10
  have top := (groundRegs (headRegs (headRegs regs))).1
  rw [← same] at h script ctx
  refine .code path ?_
  refine digestService (s := .finalize) world cover h script pcT link (by decide) regs hashingOwn
    top ?_ (fun r mem => ?_) fun v site effect script2 h2 => ?_
  · refine ⟨receiver fixed top obj,
      r11 ▸ fixed.room.own _ _ (by decide), ?_, ?_⟩
    · rw [obj, r11]
      exact (SlotsApart.spots (r := (344#64, 104)) (s := (184#64, 32)) (by decide)).reads
    · rw [r11, CoreSha.Below, call_below top]
      exact (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (184#64, 32))
        (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest top, obj, r11, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [digestSlots, spots]
  have digest := effect code (obj ▸ ctx)
  rw [r11] at digest
  exact next v site script2 digest h2

/-- The script is hashed, and the hash is compared with the program. -/
theorem programDigest (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p)) (cover' : lib.Covers (compareLibrary p))
    (size : C.hash.length = 32) (site : VerifySite (C.main src n) (programEntry + 530) u)
    (temp : HeapScript u.mem (C.sp + 184#64) q cap code) (small : code.length ≤ 32768)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (next : ∀ v d, VerifySite (C.main src n) (programEntry + 616) v →
      (v.regs 10 = 0 ↔ Sha256.sha256 code = C.hash) → HeapScript v.mem (C.sp + 152#64) d cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks d cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  refine digestBegin world cover site temp h fun v d site script ctx h =>
    digestAbsorb world cover site script small ctx h fun v site r10 script ctx h =>
      digestEnd world cover site r10 script ctx h fun v site script digest h => ?_
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have input := world.program.now trail
  have program := input.data
  have can := input.readData
  have clear := input.clearData _ List.mem_cons_self
  rw [size] at program can clear
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, link, r10, r11, r12, regs, same⟩ := digestCompare linked regs input.read
    input.even input.first
  rw [← same] at h script digest program
  refine .code path (h.compare cover' fixed program_clear ⟨pcT, rfl, link,
    (groundRegs (headRegs regs)).1, fun _ _ => rfl⟩ (by decide) (by decide) r10 r11 r12
    ⟨fixed.room.span _ _ (by decide), SlotsApart.spots (r := (18446744073709547520#64, 4096))
      (s := (184#64, 32)) (by decide)⟩
    ⟨can, clear.mono (programShape.slots programShape_calls _ (by simp [spots, callSlots]))⟩
    fun v site answer keep h2 => next v d ⟨site.pc, returnRegs regs site mainOwn⟩ ?_
      (scriptKept h fixed script keep (by decide) (by decide)) h2)
  rw [answer, program, show word 32 = (32 : Word) from rfl, digest]

end BtcLean.Impl.ISA.RV64.CoreWitness
