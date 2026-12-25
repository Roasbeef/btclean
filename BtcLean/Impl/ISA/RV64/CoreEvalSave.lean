import BtcLean.Impl.ISA.ChangesSplit
import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalPlaces
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalSaveCode

/-!
  # A copy of an element to a vector in the frame on RV64

  This joins the parts of the inlined copy constructor with the storage
  calls between them.

  Checked claims:
  * `Loaded.save`: the frame has one more vector with the contents of the
    element. One request for storage is used at most.
  * The opcode in the frame stays the same.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out t src slot ask copied small b a : Word}
  {E : EvalCall} {mine rs : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {u v : State}
  {post Fin : State → Prop} {one two : List (Nat × Word)} {tiny : Word → List (Nat × Word)}
  {r : Nat → Word} {op : Word} {held : Nat}

/-- With a finished header the block is a vector in the frame. -/
theorem Loaded.named (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks b bytes.length)) (fixed : EvalFixed p H lib S base start cell E)
    (mem : (slot, 24) ∈ spareSlots) (free : (slot, 24) ∉ vs.map Spare.header)
    (keep : Changes [(E.sp + slot, 24)] m heap) (first : readLE heap (E.sp + slot) 8 = b)
    (end_ : readLE heap (E.sp + slot + 8#64) 8 = b + word bytes.length)
    (stop : readLE heap (E.sp + slot + 16#64) 8 = b + word bytes.length)
    (null : bytes.length = 0 ↔ b = 0) (short : bytes.length ≤ 520)
    (data : ShaReply.argument m b (word bytes.length) = bytes) :
    Loaded H S base start E mine k heap n old room last out cap rows (⟨slot, b, bytes⟩ :: vs)
      [] := by
  have done := h.changes (os := [(slot, 24)]) fixed keep rfl
    (List.forall_mem_singleton.mpr fun z own => by
      obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
      exact spare_apart _ mem _ (h.slots v own') fun eq => free (eq ▸ List.mem_map_of_mem own'))
    (List.forall_mem_singleton.mpr (spare_state _ mem))
    (List.forall_mem_singleton.mpr (spare_slot mem))
  refine ⟨by simpa [Spare.blocks] using done.stage, List.forall_mem_cons.mpr
    ⟨⟨first, end_, stop, le_rfl, ?_, null, ?_⟩, done.vecs⟩,
    List.forall_mem_cons.mpr ⟨mem, done.slots⟩, ?_⟩
  · dsimp only
    omega
  · refine Eq.trans ?_ data
    by_cases none : bytes.length = 0
    · simp [none, ShaReply.argument, word]
    refine keep.argument ?_
    rw [X86.Counts.value (show bytes.length < 2 ^ 64 by omega)]
    refine Clear.apart (r := (b, bytes.length)) (List.forall_mem_singleton.mpr ?_)
    exact ((h.stage.tempAway (List.mem_append_left _ (by simp [blocks_some none]))).mono_right
      (fixed.frame.slot slot 24 (spare_slot mem))).symm
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨free, done.nodup⟩

/-- What follows the copy. -/
def Saved (p : Permissions) (H : Heap (Data p)) (lib : Library) (post Fin : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k n : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow)
    (vs : List Spare) (slot : Word) (bytes : List UInt8) (op : Word) : Prop :=
  ∀ v t, Fin v → Loaded H S base start E mine k v.mem n old room last out cap rows
    (⟨slot, t, bytes⟩ :: vs) [] → readLE v.mem (E.sp + 204#64) 4 = op → Served p lib post v

/-- The opcode survives these steps. -/
private theorem opKept (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks b bytes.length)) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, r ∈ scriptBlocks b bytes.length ∨ r ∈ spots E.sp callSlots ∨
      ∃ o ∈ spareSlots, r = (E.sp + o.1, o.2)) :
    readLE heap (E.sp + 204#64) 4 = readLE m (E.sp + 204#64) 4 := by
  refine keep.read (Clear.apart (r := (E.sp + 204#64, 4)) fun r own => ?_)
  rcases inside r own with own | own | ⟨o, own', rfl⟩
  · exact (h.stage.tempAway (List.mem_append_left _ own)).mono_right
      (fixed.frame.slot 204#64 4 (by decide))
  · obtain ⟨q, own', rfl⟩ := List.mem_map.mp own
    exact (call_cell q own').spots
  · exact (spare_cell o own').spots

/-- From the block of the vector to the end. -/
private theorem saveFill (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks b bytes.length))
    (s : Source E out rows vs src a bytes) (short : bytes.length ≤ 520)
    (mem : (slot, 24) ∈ spareSlots) (free : (slot, 24) ∉ vs.map Spare.header)
    (code : SaveCode p E out rows.length cap src slot a bytes.length u ask copied small one two tiny
      Fin held) (null : bytes.length = 0 ↔ b = 0) (hold : EvalHold E r) (regs : Regs one r)
    (block : r held = b) (cellOp : readLE m (E.sp + 204#64) 4 = op)
    (next : Saved p H lib post Fin S base start E mine k n old room last out cap rows vs slot bytes
      op) : Served p lib post ⟨ask + 2#64, r, m⟩ := by
  obtain ⟨begin_, end_, -, access⟩ := h.source fixed s short
  obtain ⟨z, path, memZ, holdZ, rest⟩ := code.hold r m b (h.stage.body fixed) begin_ end_ hold regs
    block
  refine .code path ?_
  have target : Target E out cap rows vs (E.sp + slot) := .inl ⟨slot, mem, free, rfl⟩
  have keep : Changes [(E.sp + slot, 24)] m z.mem := by rw [memZ]; exact headed_changes
  have h1 := h.target fixed target (keep.mono (by simp))
  have op1 := (opKept fixed h keep (List.forall_mem_singleton.mpr
    (.inr (.inr ⟨_, mem, rfl⟩)))).trans cellOp
  obtain ⟨first, stop⟩ : readLE z.mem (E.sp + slot) 8 = b ∧
      readLE z.mem (E.sp + slot + 16#64) 8 = b + word bytes.length := by
    rw [memZ]; exact headed_reads
  obtain ⟨-, -, data, -⟩ := h1.source fixed s short
  have done (m1 : Memory) (v : State) (h2 : Loaded H S base start E mine k m1 n old room last out
        cap rows vs (scriptBlocks b bytes.length)) (first : readLE m1 (E.sp + slot) 8 = b)
      (stop : readLE m1 (E.sp + slot + 16#64) 8 = b + word bytes.length)
      (data : ShaReply.argument m1 b (word bytes.length) = bytes)
      (op2 : readLE m1 (E.sp + 204#64) 4 = op)
      (memV : v.mem = storeLE 8 m1 (E.sp + slot + 8#64) (b + word bytes.length)) (fin : Fin v) :
      Served p lib post v := by
    have keep : Changes [(E.sp + slot, 24)] m1 v.mem := by
      rw [memV]
      exact .store (off := 8) (List.mem_singleton_self _) (by decide) rfl _ _
    refine next v b fin (h2.named fixed mem free keep ?_ ?_ ?_ null short data)
      ((opKept fixed h2 keep (List.forall_mem_singleton.mpr (.inr (.inr ⟨_, mem, rfl⟩)))).trans op2)
    · rw [memV, X86.StackReads.topSkips _ (by decide)]
      exact first
    · rw [memV, X86.StackReads.eight]
    · rw [memV, X86.StackReads.skip _ _ (by decide)]
      exact stop
  obtain ⟨pcZ, rZ, mZ⟩ := z
  dsimp only at *
  by_cases few : bytes.length ≤ 1
  · rw [ite_eq_left few] at rest
    obtain ⟨rfl, regsZ⟩ := rest
    by_cases single : bytes.length = 1
    · have none : bytes.length ≠ 0 := by omega
      have own : (b, bytes.length) ∈ scriptBlocks b bytes.length := by simp [blocks_some none]
      have write : Span p.writable b 1 := by
        have := fixed.ses.writable h.stage.work (r := (b, bytes.length)) ⟨_, List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ own)))), .refl⟩
        rwa [single] at this
      have byte : Changes [(b, bytes.length)] mZ (storeLE 1 mZ b (readLE mZ a 1)) :=
        .store (off := 0) (List.mem_singleton_self _) (by omega) (by simp) _ _
      have eq : copiedOne mZ b a bytes.length = storeLE 1 mZ b (readLE mZ a 1) :=
        ite_eq_left single
      have h2 : Loaded H S base start E mine k (copiedOne mZ b a bytes.length) n old room last out
          cap rows vs (scriptBlocks b bytes.length) := by
        rw [eq]
        rw [blocks_some none] at h1 ⊢
        exact h1.fill fixed (byte.mono (by simp))
      obtain ⟨v, path, memV, fin⟩ := code.few few rZ mZ b (h1.stage.body fixed)
        (h2.stage.body fixed) holdZ regsZ fun _ => ⟨⟨Nat.mod_one _, by
          simpa using (access none).1.field 0 1 (by omega)⟩, ⟨Nat.mod_one _, write⟩, by
          rw [← single]
          exact (h1.stage.tempAway (List.mem_append_left _ own)).mono_right fixed.frame.inside⟩
      have inside : ∀ r ∈ [(b, bytes.length)], r ∈ spots E.sp callSlots ∨
          r ∈ scriptBlocks b bytes.length := by simp [own]
      have read0 := h1.targetRead fixed target byte inside 0#64 8 (by decide)
      have read16 := h1.targetRead fixed target byte inside 16#64 8 (by decide)
      rw [BitVec.add_zero] at read0
      refine .code path (done _ v h2 ?_ ?_ ?_ ?_ memV fin) <;> rw [eq]
      · exact read0.trans first
      · exact read16.trans stop
      · exact copied_byte single data
      · exact (opKept fixed h1 byte (List.forall_mem_singleton.mpr (.inl own))).trans op1
    · have eq : copiedOne mZ b a bytes.length = mZ := ite_eq_right single
      obtain ⟨v, path, memV, fin⟩ := code.few few rZ mZ b (h1.stage.body fixed)
        (eq.symm ▸ h1.stage.body fixed) holdZ regsZ fun one => absurd one single
      rw [eq] at memV
      have nil : bytes = [] := List.length_eq_zero_iff.mp (by omega)
      exact .code path (done _ v h1 first stop (by simp [nil, ShaReply.argument, word]) op1 memV
        fin)
  · rw [ite_eq_right few] at rest
    obtain ⟨regsZ, rfl, link, x10, x11, x12⟩ := rest
    have none : bytes.length ≠ 0 := by omega
    have own : (b, bytes.length) ∈ scriptBlocks b bytes.length := by simp [blocks_some none]
    obtain ⟨read, away⟩ := (h1.source fixed s short).2.2.2 none
    have at1 := h1.stage
    rw [blocks_some none] at at1
    refine at1.copy fixed ⟨rfl, rfl, link, holdZ.all.1, fun _ _ => rfl⟩ code.even.2 (by omega) x10
      x11 x12 read away fun w site x10W keepW same _ => ?_
    have wide : Changes ((b, bytes.length) :: spots E.sp callSlots) mZ w.mem :=
      keepW.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
        List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩⟩)
    have h2 : Loaded H S base start E mine k w.mem n old room last out cap rows vs
        (scriptBlocks b bytes.length) := by
      rw [blocks_some none] at h1 ⊢
      exact h1.fill fixed wide
    have inside : ∀ r ∈ (b, bytes.length) :: spots E.sp callSlots, r ∈ spots E.sp callSlots ∨
        r ∈ scriptBlocks b bytes.length :=
      List.forall_mem_cons.mpr ⟨.inr own, fun r mem => .inl mem⟩
    have read0 := h1.targetRead fixed target wide inside 0#64 8 (by decide)
    have read16 := h1.targetRead fixed target wide inside 16#64 8 (by decide)
    rw [BitVec.add_zero] at read0
    obtain ⟨v, path, memV, fin⟩ := code.finish (by omega) w.regs w.mem b (h2.stage.body fixed)
      (holdZ.back site) (regsZ.back site fun v mem => code.kept v (by simp [mem])) x10W
    rw [← site.pc] at path
    exact .code path (done _ v h2 (read0.trans first) (read16.trans stop) (same.trans data)
      ((opKept fixed h1 wide (List.forall_mem_cons.mpr ⟨.inl own, fun r mem =>
        .inr (.inl mem)⟩)).trans op1) memV fin)

/-- The frame gets a copy of one element. -/
theorem Loaded.save (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (s : Source E out rows vs src a bytes) (short : bytes.length ≤ 520)
    (mem : (slot, 24) ∈ spareSlots) (free : (slot, 24) ∉ vs.map Spare.header)
    (code : SaveCode p E out rows.length cap src slot a bytes.length u ask copied small one two tiny
      Fin held)
    (next : Saved p H lib post Fin S base start E mine k n old room last out cap rows vs slot bytes
      (readLE u.mem (E.sp + 204#64) 4)) (scratch : held ∉ 0 :: 2 :: saved := by decide) :
    Served p lib post u := by
  obtain ⟨begin_, end_, -, -⟩ := h.source fixed s short
  obtain ⟨z, path, keep, hold, regs, rest⟩ := code.enter (h.stage.body fixed) begin_ end_
  refine .code path ?_
  have target : Target E out cap rows vs (E.sp + slot) := .inl ⟨slot, mem, free, rfl⟩
  have h1 := h.target fixed target (keep.mono (by simp))
  have op1 : readLE z.mem (E.sp + 204#64) 4 = readLE u.mem (E.sp + 204#64) 4 :=
    keep.read (Clear.apart (r := (E.sp + 204#64, 4))
      (List.forall_mem_singleton.mpr (spare_cell _ mem).spots))
  obtain ⟨pcZ, rZ, mZ⟩ := z
  dsimp only at *
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨rfl, block⟩ := rest
    have blocks : scriptBlocks 0 bytes.length = [] := ite_eq_left none
    exact saveFill (b := 0) fixed (by rw [blocks]; exact h1.fewer) s short mem free code
      (by simp [none]) hold regs block op1 next
  · rw [ite_eq_right none] at rest
    obtain ⟨rfl, link, x10⟩ := rest
    refine h1.create fixed ⟨rfl, rfl, link, hold.all.1, fun _ _ => rfl⟩ code.even.1 x10 (by omega)
      (by unfold heapLimit; omega) fun v site nonnull same h2 => ?_
    obtain ⟨y, path, eq⟩ := code.taken v.regs v.mem (fixed.linked.work fixed.ses h2.stage.work)
    rw [← site.pc] at path
    refine .code path ?_
    rw [eq]
    refine saveFill (b := v.regs 10) fixed (by rw [blocks_some none]; exact h2) s short mem free
      code ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩
      ((hold.back site).keep fun j mem => ?_) (fun w own => ?_)
      (by simp [put_apply, show held ≠ 0 from fun eq => scratch (by simp [eq])])
      ((same 204#64 4 (by decide) (by decide)).trans op1) next
    · have : ∀ j ∈ evalKept, j ∈ 2 :: saved := by decide
      have other : j ≠ held := fun eq => scratch (eq ▸ List.mem_cons_of_mem _ (this j mem))
      simp [put_apply, other]
    have other : w.1 ≠ held := fun eq =>
      scratch (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (code.kept w (by simp [own]))))
    simpa [put_apply, other] using
      (regs.back site fun v mem => code.kept v (by simp [mem])) w own

end BtcLean.Impl.ISA.RV64.CoreEval
