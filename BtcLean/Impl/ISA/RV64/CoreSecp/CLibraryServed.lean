import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.CoreSecp.Served
import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.Secp.Storage

/-!
  # The memory functions that the secp256k1 code calls

  The code of secp256k1 calls `memcpy` and `memset`. The spend theorems already assume a
  contract for them, `Chain.byteLibrary`. This module derives from that contract what the proofs
  of the secp256k1 code need.

  Checked claims:
  * A library that covers the contract of the C library serves the calls that copy 32 or 64
    bytes and the call that fills 64 bytes. These calls need no further assumption.
  * The values of the calls are a copy and a fill.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg DisjointRead)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.RV64.CoreSpend (AbiEntry Copying)
open BtcLean.Impl.ISA.RV64.Chain (byteLibrary coreRV64MemsetPLTBase Filling)
open BtcLean.Impl.ISA.EvalImages (coreRV64MemcpyPLTBase)
open Wide

/-- A copy returns the words of its source. -/
def copyWords : Result := fun args j => args.getD j 0

/-- A fill returns words with the byte of its second argument. -/
def fillWords : Result := fun args _ => readLE (fun _ => (args.getD 0 0).setWidth 8) 0 8

private theorem row_copy (a b : List Word) (n : Nat) (size : a.length = n) :
    Secp.row copyWords n (a ++ b) = a := by
  subst size
  refine List.ext_getElem (by simp [Secp.row]) fun i one two => ?_
  simp only [Secp.row, List.getElem_map, List.getElem_range, copyWords]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left two, List.getElem?_eq_getElem two]
  rfl

theorem copyWords_copies : Copies copyWords := fun a size => row_copy a _ 8 size

theorem copyWords_copies32 : Copies32 copyWords := fun a size => row_copy a _ 4 size

theorem fillWords_fills : Fills fillWords := fun _ _ => by
  change readLE (fun _ => (0 : BitVec 8)) 0 8 = 0
  decide

private theorem read_bytes {m m' : Memory} {a b : Word} {n : Nat}
    (same : ∀ i < n, m (a + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i)) :
    readLE m a n = readLE m' b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, ih fun i lt => same i (by omega), same n (by omega)]

variable {p q : Permissions} {lib : Library} {code : Memory → Prop}

private theorem span_more {permit more : Word → Prop} {a : Word} {n : Nat} (h : Span permit a n)
    (le : ∀ x, permit x → more x) : Span more a n := ⟨h.1, fun i lt => le _ (h.2 i lt)⟩

/-- A part of a copy or of a fill. -/
private theorem part_at {m m' : Memory} {a b : Word} {words : Nat}
    (bytes : ∀ i < 8 * words, m' (a + Tokenizer.word i) = m (b + Tokenizer.word i))
    (k : Nat) (lt : k < words) :
    readLE m' (a + BitVec.ofNat 64 (8 * k)) 8 = readLE m (b + BitVec.ofNat 64 (8 * k)) 8 := by
  refine read_bytes fun i small => ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact bytes _ (by omega)

/-- The destination and the source of a copy. -/
private def copyObjects (n : Nat) : List Object :=
  [⟨10, 0, n, 0, false, 1, false, true⟩, ⟨11, 0, n, 0, false, 1, true, false⟩]

private theorem whole_words (r n : Nat) (rd wr : Bool) (m : Memory) (a : Word) :
    (⟨r, 0, n, 0, false, 1, rd, wr⟩ : Object).wordsAt m a =
      (List.range n).map fun k => readLE m (a + BitVec.ofNat 64 (8 * k)) 8 := by
  refine List.map_congr_left fun k mem => ?_
  have : (⟨r, 0, n, 0, false, 1, rd, wr⟩ : Object).width k = 8 := by
    have lt : k < n := List.mem_range.mp mem
    unfold Object.width
    rw [show Nat.blt k n = true from Nat.blt_eq.mpr lt]
  rw [this]

/-- The calls of `memcpy` with whole words. -/
private theorem copy_serves (bytes : lib.Covers (byteLibrary p))
    (le : ∀ x, q.writable x → p.writable x) (rd : q.readable = p.readable)
    (c : Callee) (words : Nat)
    (entry : c.entry = 0x60d60)
    (objects : c.objects = copyObjects words)
    (scalars : c.scalars = [12]) (fixed : c.fixed = [(12, 8 * words)]) (sp : c.sp = 2)
    (frame : c.frame = 512) (result : c.result = none) (kept : c.kept = 10 :: saved)
    (small : 8 * words < 4096) : Serves q lib code c copyWords := by
  intro u pc even _ same layout
  have shapes : c.shapes = [⟨2, 0, 4096, 16, true⟩, ⟨13, 0, 8 * words, 1, true⟩,
      ⟨14, 0, 8 * words, 1, false⟩] := by
    rw [Callee.shapes, Callee.stack, objects, frame]
    simp [copyObjects, Callee.shape, Object.size, Object.rest]
  generalize placed : c.place (reg u.regs 1) (reg u.regs) = A at layout
  have low : Reflect.Shape.start A ⟨2, 0, 4096, 16, true⟩ = u.regs 2 - 4096 := by
    subst placed
    change reg u.regs c.sp - BitVec.ofNat 64 (8 * c.frame) + 0#64 = _
    rw [sp, frame, BitVec.add_zero]
    rfl
  have target : Reflect.Shape.start A ⟨13, 0, 8 * words, 1, true⟩ = u.regs 10 := by
    subst placed
    change u.regs 10 + 0#64 = _
    exact BitVec.add_zero _
  have source : Reflect.Shape.start A ⟨14, 0, 8 * words, 1, false⟩ = u.regs 11 := by
    subst placed
    change u.regs 11 + 0#64 = _
    exact BitVec.add_zero _
  rw [shapes] at layout
  have fit0 := layout.fits 0 _ rfl
  have fit1 := layout.fits 1 _ rfl
  have fit2 := layout.fits 2 _ rfl
  have away1 := layout.apart 0 1 _ _ rfl rfl (by decide) rfl
  have away2 := layout.apart 0 2 _ _ rfl rfl (by decide) rfl
  have between := layout.apart 1 2 _ _ rfl rfl (by decide) rfl
  rw [low, target] at away1
  rw [low, source] at away2
  rw [target, source] at between
  have readable : Span q.readable (u.regs 2 - 4096) 4096 := low ▸ fit0.readable
  have writable : Span q.writable (u.regs 2 - 4096) 4096 := low ▸ fit0.writable rfl
  have size : (u.regs 12).toNat = 8 * words := by
    have value : u.regs 12 = BitVec.ofNat 64 (8 * words) :=
      same.2 (12, 8 * words) (by rw [fixed]; exact .head _)
    rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have aligned : (u.regs 2).toNat % 16 = 0 := by
    have := fit0.aligned
    rw [low] at this
    change (u.regs 2 - 4096#64).toNat % 16 = 0 at this
    bv_omega
  have at_ : u.pc = coreRV64MemcpyPLTBase := by
    rw [pc, entry]
    rfl
  have object : Span q.writable (u.regs 10) (8 * words) := target ▸ fit1.writable rfl
  have origin : Span q.readable (u.regs 11) (8 * words) := source ▸ fit2.readable
  rw [← size] at between away1 away2
  have ready : (byteLibrary p).ready u :=
    ⟨⟨aligned, even, rd ▸ readable, span_more writable le⟩, .inl ⟨at_,
      ⟨size.symm ▸ rd ▸ origin, size.symm ▸ span_more object le, away2, away1⟩, between⟩⟩
  obtain ⟨admitted, answered, allowed⟩ := bytes u ready
  refine Leads.call admitted answered fun t reply => .done ?_
  obtain ⟨back, copied, -⟩ := allowed t reply
  obtain ⟨changes, copy, returned⟩ := copied at_
  rw [size] at changes copy
  have unchanged (x : Word) (one : 8 * words ≤ (x - u.regs 10).toNat)
      (two : 4096 ≤ (x - (u.regs 2 - 4096)).toNat) : t.mem x = u.mem x := by
    refine changes x fun r mem => ?_
    simp only [CoreSpend.heapScratch, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact one
    · exact two
  refine ⟨back.pc, fun x no => unchanged x ?_ ?_, ?_⟩
  · refine Nat.le_of_not_lt fun inside => no ?_
    have := object.2 _ inside
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · refine Nat.le_of_not_lt fun inside => no ?_
    have := writable.2 _ inside
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have written : (List.range words).map (fun k =>
        readLE t.mem (u.regs 10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * k)) 8) =
      (List.range words).map (fun k =>
        readLE u.mem (u.regs 11 + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * k)) 8) := by
    refine List.map_congr_left fun k mem => ?_
    rw [BitVec.add_zero, BitVec.add_zero]
    exact part_at copy k (List.mem_range.mp mem)
  have outs : c.outs (reg u.regs) t.mem (reg t.regs) =
      (List.range words).map (fun k =>
        readLE u.mem (u.regs 11 + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * k)) 8) := by
    rw [Callee.outs, objects, result, ← written]; unfold copyObjects
    simp only [gathered, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Option.map_none, Option.toList_none]
    exact whole_words _ _ _ _ _ _
  have args : c.args (reg u.regs) u.mem = (List.range words).map (fun k =>
      readLE u.mem (u.regs 11 + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * k)) 8) ++
        [u.regs 12] := by
    rw [Callee.args, objects, scalars]; unfold copyObjects
    simp only [gathered, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.map_cons, List.map_nil]
    exact congrArg₂ _ (whole_words _ _ _ _ _ _) rfl
  refine ⟨fun i mem => ?_, fun j x got => ?_, fun x gap => unchanged x ?_ ?_⟩
  · rw [kept] at mem
    have keep (i : Nat) (mem : i ∈ CoreSha.saved) : reg t.regs i = reg u.regs i := by
      have ne : i ≠ 0 := by
        rintro rfl
        simp [CoreSha.saved] at mem
      simp only [reg, ite_eq_right ne]
      exact back.kept i mem
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact returned
    · exact back.top
    all_goals exact keep _ (by decide)
  · rw [outs] at got
    have lt : j < words := by
      have := (List.getElem?_eq_some_iff.mp got).1
      rwa [List.length_map, List.length_range] at this
    rw [copyWords, args, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rwa [List.length_map, List.length_range]), got]
    rfl
  · have := gap ⟨13, 0, 8 * words, 1, true⟩ (by rw [shapes]; exact .tail _ (.head _)) rfl
    have start : Reflect.Shape.start (c.place 0 (reg u.regs)) ⟨13, 0, 8 * words, 1, true⟩ =
        u.regs 10 := by
      change u.regs 10 + 0#64 = _
      exact BitVec.add_zero _
    rwa [start] at this
  · have := gap ⟨2, 0, 4096, 16, true⟩ (by rw [shapes]; exact .head _) rfl
    have start : Reflect.Shape.start (c.place 0 (reg u.regs)) ⟨2, 0, 4096, 16, true⟩ =
        u.regs 2 - 4096 := by
      change reg u.regs c.sp - BitVec.ofNat 64 (8 * c.frame) + 0#64 = _
      rw [sp, frame, BitVec.add_zero]
      rfl
    rwa [start] at this

/-- `memcpy` with 64 bytes. -/
theorem copy64_serves (bytes : lib.Covers (byteLibrary p))
    (le : ∀ x, q.writable x → p.writable x) (rd : q.readable = p.readable) :
    Serves q lib code copy64 copyWords :=
  copy_serves bytes le rd copy64 8 rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- `memcpy` with 32 bytes. -/
theorem copy32_serves (bytes : lib.Covers (byteLibrary p))
    (le : ∀ x, q.writable x → p.writable x) (rd : q.readable = p.readable) :
    Serves q lib code copy32 copyWords :=
  copy_serves bytes le rd copy32 4 rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- `memset` with 64 bytes. -/
theorem fill64_serves (bytes : lib.Covers (byteLibrary p))
    (le : ∀ x, q.writable x → p.writable x) (rd : q.readable = p.readable) :
    Serves q lib code fill64 fillWords := by
  intro u pc even _ same layout
  have shapes : fill64.shapes = [⟨2, 0, 4096, 16, true⟩, ⟨13, 0, 64, 1, true⟩] := rfl
  have low : Reflect.Shape.start (fill64.place (reg u.regs 1) (reg u.regs))
      ⟨2, 0, 4096, 16, true⟩ = u.regs 2 - 4096 := by
    change u.regs 2 - 4096#64 + 0#64 = _
    exact BitVec.add_zero _
  have target : Reflect.Shape.start (fill64.place (reg u.regs 1) (reg u.regs))
      ⟨13, 0, 64, 1, true⟩ = u.regs 10 := by
    change u.regs 10 + 0#64 = _
    exact BitVec.add_zero _
  rw [shapes] at layout
  have fit0 := layout.fits 0 _ rfl
  have fit1 := layout.fits 1 _ rfl
  have away := layout.apart 0 1 _ _ rfl rfl (by decide) rfl
  rw [low, target] at away
  have readable : Span q.readable (u.regs 2 - 4096) 4096 := low ▸ fit0.readable
  have writable : Span q.writable (u.regs 2 - 4096) 4096 := low ▸ fit0.writable rfl
  have object : Span q.writable (u.regs 10) 64 := target ▸ fit1.writable rfl
  have size : (u.regs 12).toNat = 64 := by
    have value : u.regs 12 = BitVec.ofNat 64 64 := same.2 (12, 64) (.head _)
    rw [value]
    rfl
  have aligned : (u.regs 2).toNat % 16 = 0 := by
    have := fit0.aligned
    rw [low] at this
    change (u.regs 2 - 4096#64).toNat % 16 = 0 at this
    bv_omega
  have at_ : u.pc = coreRV64MemsetPLTBase := pc
  have filling : Filling p u := by
    unfold Filling
    rw [size]
    exact ⟨span_more object le, away⟩
  have ready : (byteLibrary p).ready u :=
    ⟨⟨aligned, even, rd ▸ readable, span_more writable le⟩, .inr ⟨at_, filling⟩⟩
  obtain ⟨admitted, answered, allowed⟩ := bytes u ready
  refine Leads.call admitted answered fun t reply => .done ?_
  obtain ⟨back, -, filled⟩ := allowed t reply
  obtain ⟨changes, fill, returned⟩ := filled at_
  rw [size] at changes fill
  have unchanged (x : Word) (one : 64 ≤ (x - u.regs 10).toNat)
      (two : 4096 ≤ (x - (u.regs 2 - 4096)).toNat) : t.mem x = u.mem x := by
    refine changes x fun r mem => ?_
    simp only [CoreSpend.heapScratch, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact one
    · exact two
  refine ⟨back.pc, fun x no => unchanged x ?_ ?_, ?_⟩
  · refine Nat.le_of_not_lt fun inside => no ?_
    have := object.2 _ inside
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · refine Nat.le_of_not_lt fun inside => no ?_
    have := writable.2 _ inside
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have outs : fill64.outs (reg u.regs) t.mem (reg t.regs) = (List.range 8).map (fun k =>
      readLE t.mem (u.regs 10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * k)) 8) := by
    simp only [Callee.outs, fill64, gathered, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Option.map_none, Option.toList_none]
    rfl
  have args : fill64.args (reg u.regs) u.mem = [u.regs 11, u.regs 12] := rfl
  refine ⟨fun i mem => ?_, fun j x got => ?_, fun x gap => unchanged x ?_ ?_⟩
  · have keep (i : Nat) (mem : i ∈ CoreSha.saved) : reg t.regs i = reg u.regs i := by
      have ne : i ≠ 0 := by
        rintro rfl
        simp [CoreSha.saved] at mem
      simp only [reg, ite_eq_right ne]
      exact back.kept i mem
    simp only [fill64, saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact returned
    · exact back.top
    all_goals exact keep _ (by decide)
  · rw [outs, List.getElem?_map] at got
    obtain ⟨k, index, rfl⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp index
    rw [List.getElem_range] at value
    rw [List.length_range] at lt
    subst value
    rw [fillWords, args, BitVec.add_zero]
    refine read_bytes fun i small => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fill _ (by omega)
  · have := gap ⟨13, 0, 64, 1, true⟩ (.tail _ (.head _)) rfl
    have start : Reflect.Shape.start (fill64.place 0 (reg u.regs)) ⟨13, 0, 64, 1, true⟩ =
        u.regs 10 := by
      change u.regs 10 + 0#64 = _
      exact BitVec.add_zero _
    rwa [start] at this
  · have := gap ⟨2, 0, 4096, 16, true⟩ (.head _) rfl
    have start : Reflect.Shape.start (fill64.place 0 (reg u.regs)) ⟨2, 0, 4096, 16, true⟩ =
        u.regs 2 - 4096 := by
      change u.regs 2 - 4096#64 + 0#64 = _
      exact BitVec.add_zero _
    rwa [start] at this

end BtcLean.Impl.ISA.RV64.CoreSecp
