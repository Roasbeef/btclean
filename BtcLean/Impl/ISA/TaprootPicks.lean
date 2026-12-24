import BtcLean.Impl.ISA.TaprootChosen

/-!
  # What each option of the btcd BIP341 signature hash stores

  One option stores the BIP342 extension, and the other one stores the hash of
  the annex. Each option leaves the fields of the other one alone.

  Checked claims:
  * After its stores, the options object holds the new selection.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g q b d ptr : Word}
  {I : Word → Prop} {start first m heap : Memory} {os : List (Word × Nat)} {x : Picked}
  {cost k : Nat} {annex : List UInt8} {ext : ScriptPathExtension}

/-- An option may change the object and its spill slots, which start at the
offset `k` in the frame of its caller. -/
abbrev touched (a : StackArea) (q : Word) (k : Nat) : List (Word × Nat) :=
  (q, 64) :: GoLocals.parts a [(k, 16)]

/-- A hash outside the object keeps its bytes. -/
theorem Chosen.hash (h : Chosen p H a I first os q x m) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp (touched a q k) cost m heap) (high : k + 16 ≤ a.top)
    (span : Span (fun x => p.readable x ∧ Among I os x) b 32) (apart : DisjointRead q 64 b 32) :
    ShaReply.argument heap b 32 = ShaReply.argument m b 32 := by
  refine e.argument (len := 32) (span.mono fun y mem => ?_) fun r mem => ?_
  · rcases mem.2 with mem | ⟨r, mem, near⟩
    · exact f.safe y mem
    have safe := (h.fresh r mem).1.safe.2 _ near
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at safe
  rcases List.mem_cons.mp mem with rfl | mem
  · exact apart
  obtain rfl := List.mem_singleton.mp mem
  refine f.held.apart (span.mono fun y mem => ?_) (by omega)
  rcases mem.2 with mem | ⟨r, mem, near⟩
  · exact f.off y mem
  have off := (h.fresh r mem).1.off.2 _ near
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at off

/-- The option of the script path stores the extension. -/
theorem Chosen.version (h : Chosen p H a I first os q x m) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp (touched a q k) cost m heap) (high : k + 16 ≤ a.top)
    (flag : heap q = 1)
    (same : ∀ off ∈ [8, 16, 24], readLE heap (q + word off) 8 = readLE m (q + word off) 8)
    (ptrAt : readLE heap (q + 32) 8 = ptr) (size : readLE heap (q + 40) 8 = 32)
    (room : 32 ≤ (readLE heap (q + 48) 8).toNat)
    (span : Span (fun x => p.readable x ∧ I x) ptr 32)
    (bytes : ShaReply.argument m ptr 32 = ext.tapleafHash.bytes)
    (key : heap (q + 56) = ext.keyVersion.toBitVec)
    (pos : readLE heap (q + 60) 4 = ext.codeSeparatorPosition.toBitVec.zeroExtend 64) :
    Chosen p H a I first os q (x.1, some ext) heap := by
  have apart : DisjointRead q 64 ptr 32 := fun i hi =>
    (h.fresh _ h.object).1.apart _ (span.2 i hi).2
  have span : Span (fun x => p.readable x ∧ Among I os x) ptr 32 :=
    span.mono fun y mem => ⟨mem.1, .inl mem.2⟩
  have at8 : readLE heap (q + 8) 8 = readLE m (q + 8) 8 := same 8 (by simp)
  exact {
    fresh := fun r mem => ⟨(h.fresh r mem).1.after e.grown, (h.fresh r mem).2⟩
    object := h.object
    annex := fun some => by
      rw [at8]
      exact h.annex some
    leaf := fun _ => by
      rw [ptrAt]
      exact apart
    holds := {
      object := h.holds.object
      aligned := h.holds.aligned
      flag := flag
      plain := fun none => at8.trans (h.holds.plain none)
      annexed := fun a some => by
        obtain ⟨full, slice⟩ := h.holds.annexed a some
        refine ⟨at8 ▸ full, ?_, ?_, at8 ▸ slice.span, ?_⟩
        · rw [BitVec.add_assoc]
          exact (same 16 (by simp)).trans (by rw [← slice.size, BitVec.add_assoc]; rfl)
        · have room := slice.room
          rw [BitVec.add_assoc] at room ⊢
          rwa [show readLE heap (q + (8 + 16)) 8 = _ from same 24 (by simp)]
        rw [at8, h.hash f e high slice.span (h.annex (by
          change x.1 = _ at some
          rw [some]
          exact Option.some_ne_none _))]
        exact slice.bytes
      leaf := fun y one => by
        obtain rfl := Option.some.inj one
        refine ⟨⟨?_, ?_, ptrAt ▸ span, ?_⟩, key, pos⟩
        · rw [BitVec.add_assoc]
          exact size
        · rw [BitVec.add_assoc]
          exact room
        rw [ptrAt, h.hash f e high span apart]
        exact bytes } }

/-- The option of the annex stores a hash in a new object. -/
theorem Chosen.annexed (h : Chosen p H a I first os q x m) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp (touched a q k) cost m heap) (high : k + 16 ≤ a.top)
    (live : ∀ y, H.live first y → H.live m y) (own : GoOwned p H a I d 32 heap)
    (free : ∀ i, i < 32 → ¬H.live m (d + word i)) (full : d ≠ 0) (flag : heap q = m q)
    (same : ∀ off ∈ [32, 40, 48], readLE heap (q + word off) 8 = readLE m (q + word off) 8)
    (ptrAt : readLE heap (q + 8) 8 = d) (size : readLE heap (q + 16) 8 = 32)
    (room : 32 ≤ (readLE heap (q + 24) 8).toNat)
    (bytes : ShaReply.argument heap d 32 = Script.Sighash.Taproot.shaAnnex annex)
    (key : heap (q + 56) = m (q + 56)) (pos : readLE heap (q + 60) 4 = readLE m (q + 60) 4) :
    Chosen p H a I first ((d, 32) :: os) q (some annex, x.2) heap := by
  have obj := (h.fresh _ h.object).1
  have fresh : GoLocals.Fresh p H a I first heap ((d, 32) :: os) := fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨own, fun i hi was => free i hi (live _ was)⟩
    exact ⟨(h.fresh r mem).1.after e.grown, (h.fresh r mem).2⟩
  have more {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ Among I os x) b n) :
      Span (fun x => p.readable x ∧ Among I ((d, 32) :: os) x) b n :=
    span.mono fun y mem => ⟨mem.1, mem.2.imp_right fun ⟨r, one, near⟩ => ⟨r, .tail _ one, near⟩⟩
  have apart : DisjointRead q 64 d 32 := (obj.miss free).flip
  have at32 : readLE heap (q + 32) 8 = readLE m (q + 32) 8 := same 32 (by simp)
  exact {
    fresh := fresh
    object := .tail _ h.object
    annex := fun _ => by
      rw [ptrAt]
      exact apart
    leaf := fun some => by
      rw [at32]
      exact h.leaf some
    holds := {
      object := more h.holds.object
      aligned := h.holds.aligned
      flag := flag.trans h.holds.flag
      plain := fun no => by cases no
      annexed := fun y one => by
        obtain rfl := Option.some.inj one
        refine ⟨ptrAt ▸ full, ?_, ?_, ptrAt ▸ Chosen.span fresh (.head _), ptrAt ▸ bytes⟩
        · rw [BitVec.add_assoc]
          exact size
        rw [BitVec.add_assoc]
        exact room
      leaf := fun y some => by
        obtain ⟨slice, key', pos'⟩ := h.holds.leaf y some
        refine ⟨⟨?_, ?_, at32 ▸ more slice.span, ?_⟩, key.trans key', pos.trans pos'⟩
        · rw [BitVec.add_assoc]
          exact (same 40 (by simp)).trans (by rw [← slice.size, BitVec.add_assoc]; rfl)
        · have room := slice.room
          rw [BitVec.add_assoc] at room ⊢
          rwa [show readLE heap (q + (32 + 16)) 8 = _ from same 48 (by simp)]
        rw [at32, h.hash f e high slice.span (h.leaf (by
          change x.2 = _ at some
          rw [some]
          exact Option.some_ne_none _))]
        exact slice.bytes } }

end BtcLean.Impl.ISA.Taproot
