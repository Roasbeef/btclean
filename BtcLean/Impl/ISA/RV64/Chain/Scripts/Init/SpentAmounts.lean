import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The hash over the spent amounts in Core on RV64

  `GetSpentAmountsSHA256` hashes the amount of every spent output. The vector of
  the spent outputs is in writable memory: `Init` moved it into the data object.

  Checked claims:
  * `leads_spentAmountsHash`: the function stores the SHA-256 of all amounts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {cell a b sp : Word} {m heap : Memory}
  {r u : Nat → Word} {pre : List UInt8} {v : UInt64} {vs : List UInt64} {stop : Word}

/-- The stack of the loop: the called functions, the word for the amount and the
hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4096#64, 4096), (sp + 8#64, 8), (sp + 16#64, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [2, 9, 18, 19, 20, 21, 3, 4, 22, 23, 24, 25, 26, 27]

/-- The saved registers that the function does not use. -/
private abbrev idle : List Nat := [3, 4, 22, 23, 24, 25, 26, 27]

private theorem roundFrozen (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (changes : Changes (roundRanges sp) m heap) : Frozen p m heap := by
  have top : Span p.writable (sp - 4096#64) 4288 := stack.write
  refine Frozen.changes changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned p.readable p.writable 16 (sp - 4096#64, 4096))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp + 8#64, 8))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp + 16#64, 104))

private theorem encode_amounts : ∀ l : List UInt64, encodeElems l = l.flatMap Codec.encode
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, ← encode_amounts l]
    rfl

set_option maxRecDepth 65536 in
/-- One round: the amount goes to the hasher. -/
private theorem amountsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (own : Owned p.readable p.writable 8 (a, 40))
    (value : readLE heap a 8 = v.toBitVec) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 8 < 2 ^ 64) (u2 : u 2 = sp) (u8 : u 8 = a)
    (u9 : u 9 = sp + 16#64) (u18 : u 18 = stop) (u19 : u 19 = sp + 8#64) :
    Leads p lib ⟨coreRV64AmountsHashBase + 86#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64AmountsHashBase + 108#64
          else coreRV64AmountsHashBase + 86#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode v) ∧
          Changes (roundRanges sp) heap out ∧ q 8 = a + 40#64 ∧ Keeps loopKept q u) := by
  have width : (Codec.encode v).length = 8 := encodeBitVecLE_length 8 _
  have code' := codes .amountsHash
  rv_run code' 86 108
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 8#64, 8)]) (by rv_fact) (by region))
    (text := spells_value (x := v) (by rv_fact)) (length := width) (small := by omega)
    with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  have code' := codes .amountsHash
  rv_run code' 86 108
  refine .done ⟨?_, ?_⟩
  · dsimp only
    split <;> rfl
  dsimp only
  exact ⟨prior, changes, by rv_fact, by rv_keeps⟩

private theorem amountsLoop (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (own : Owned p.readable p.writable 8 (a, 40 * (v :: vs).length))
    (gap : Apart (sp - 4096#64, 4288) (a, 40 * (v :: vs).length))
    (values : ∀ j, ∀ lt : j < (v :: vs).length,
      readLE heap (a + BitVec.ofNat 64 (40 * j)) 8 = (v :: vs)[j].toBitVec)
    (room : 40 * (v :: vs).length < 2 ^ 64) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 8 * (v :: vs).length < 2 ^ 64) (u2 : u 2 = sp) (u8 : u 8 = a)
    (u9 : u 9 = sp + 16#64) (u18 : u 18 = a + BitVec.ofNat 64 (40 * (v :: vs).length))
    (u19 : u 19 = sp + 8#64) :
    Leads p lib ⟨coreRV64AmountsHashBase + 86#64, u, heap⟩
      (Reached (coreRV64AmountsHashBase + 108#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ (v :: vs).flatMap Codec.encode) ∧
          Changes (roundRanges sp) heap out ∧ Keeps loopKept q u) := by
  induction vs generalizing v a pre u heap with
  | nil =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at own gap u18 small
    have value : readLE heap a 8 = v.toBitVec := by
      have := values 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at this
    refine (amountsStep (stop := a + 40#64) cover keep codes hasher stack own value prior
      (by omega) u2 u8 u9 u18 u19).mono fun t h => ?_
    obtain ⟨at_, hashed, changes, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, by simpa using hashed, changes, keeps⟩
  | cons w ws ih =>
    have length : (v :: w :: ws).length = ws.length + 2 := rfl
    have length' : (w :: ws).length = ws.length + 1 := rfl
    have value : readLE heap a 8 = v.toBitVec := by
      have := values 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at this
    have whole : (40 * (v :: w :: ws).length) = 40 * (w :: ws).length + 40 := by
      rw [length, length']
      omega
    have head : Owned p.readable p.writable 8 (a, 40) := by
      have slice := owned_slice own (o := 0) (k := 40) (by omega)
      rw [BitVec.add_zero] at slice
      exact ⟨⟨own.aligned, slice.read⟩, slice.write⟩
    have after : Part (a + 40#64, 40 * (w :: ws).length) (a, 40 * (v :: w :: ws).length) :=
      part_slice (o := 40) (by omega)
    have tail : Owned p.readable p.writable 8 (a + 40#64, 40 * (w :: ws).length) := by
      have slice := owned_slice own (o := 40) (k := 40 * (w :: ws).length) (by omega)
      refine ⟨⟨?_, slice.read⟩, slice.write⟩
      have word8 : a.toNat % 8 = 0 := own.aligned
      change (a + 40#64).toNat % 8 = 0
      rw [BitVec.toNat_add, show (40#64).toNat = 40 from rfl]
      omega
    have far : Apart (sp - 4096#64, 4288) (a + 40#64, 40 * (w :: ws).length) :=
      gap.mono_right after
    refine (amountsStep (stop := a + BitVec.ofNat 64 (40 * (v :: w :: ws).length)) cover keep
      codes hasher stack head value prior (by rw [length] at small; omega)
      u2 u8 u9 u18 u19).bind ?_
    rintro ⟨_, q, h⟩ ⟨at_, hashed, changes, q8, keeps⟩
    dsimp only at at_ hashed changes q8 keeps
    rw [ite_eq_right (offsets_apart (a := a) (i := 40 * (v :: w :: ws).length) (j := 40)
      (by rw [length]; omega) room (by decide))] at at_
    subst at_
    have frozen := roundFrozen stack changes
    have rest : ∀ j, ∀ lt : j < (w :: ws).length,
        readLE h (a + 40#64 + BitVec.ofNat 64 (40 * j)) 8 = (w :: ws)[j].toBitVec := by
      intro j lt
      have at_ : a + 40#64 + BitVec.ofNat 64 (40 * j) = a + BitVec.ofNat 64 (40 * (j + 1)) := by
        rw [BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add]
      have clear : Clear (roundRanges sp) (a + 40#64 + BitVec.ofNat 64 (40 * j)) 8 := by
        intro g mem
        have one : Part g (sp - 4096#64, 4288) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl <;> region
        exact ((far.mono one).mono_right (part_slice (o := 40 * j) (by omega))).reads
      rw [changes.read clear, at_]
      exact values (j + 1) (Nat.succ_lt_succ lt)
    refine (ih (v := w) (a := a + 40#64) (u := q) (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (own := tail) (gap := far) (values := rest)
      (room := by rw [length']; rw [length] at room; omega) (prior := hashed)
      (small := ?_) (u2 := ?_) (u8 := q8) (u9 := ?_)
      (u18 := ?_) (u19 := ?_)).mono fun t h => ?_
    · have width : (Codec.encode v).length = 8 := encodeBitVecLE_length 8 _
      rw [length] at small
      rw [List.length_append, width, length']
      omega
    · rw [keeps 2 (by decide), u2]
    · rw [keeps 9 (by decide), u9]
    · rw [keeps 18 (by decide), u18, BitVec.add_assoc]
      exact next_rows
    · rw [keeps 19 (by decide), u19]
    · obtain ⟨at_, hashed, changes', keeps'⟩ := h
      refine ⟨at_, ?_, changes.trans changes', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

set_option maxRecDepth 65536 in
/-- `GetSpentAmountsSHA256` stores at A0 the SHA-256 of the amounts of the
outputs in the vector at A1. -/
theorem leads_spentAmountsHash (host : Host p lib cell m)
    (codes : Linked p CoreInitRV64.image m) (cover : lib.Covers (CoreSha.library p))
    (hasher : Linked p hasherImage m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (header : Owned p.readable p.writable 8 (r 11, 16)) (first : readLE m (r 11) 8 = b)
    (last : readLE m (r 11 + 8#64) 8 = b + BitVec.ofNat 64 (40 * vs.length))
    (records : Owned p.readable p.writable 8 (b, 40 * vs.length))
    (values : ∀ j, ∀ lt : j < vs.length,
      readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = vs[j].toBitVec)
    (count : vs.length < 2 ^ 31)
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4288#64, 4288) (r 10, 32))
    (headerGap : Apart (r 2 - 4288#64, 4288) (r 11, 16))
    (recordsGap : Apart (r 2 - 4288#64, 4288) (b, 40 * vs.length)) :
    Leads p lib ⟨coreRV64AmountsHashBase, r, m⟩
      (Returned ⟨coreRV64AmountsHashBase, r, m⟩ [(r 10, 32), (r 2 - 4288#64, 4288)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) (Sha256.sha256 (encodeElems vs)) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  have code' := codes .amountsHash
  rv_run code' 86 108
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q h1 changes1 prior
  have kept : Changes [(r 2 - 4288#64, 4288)] m h1 := by region
  have first1 : readLE h1 (r 11) 8 = b := (kept.read (by region)).trans first
  have last1 : readLE h1 (r 11 + 8#64) 8 = b + BitVec.ofNat 64 (40 * vs.length) :=
    (kept.read (by region)).trans last
  have values1 : ∀ j, ∀ lt : j < vs.length,
      readLE h1 (b + BitVec.ofNat 64 (40 * j)) 8 = vs[j].toBitVec := fun j lt =>
    (kept.read (by region)).trans (values j lt)
  have code' := codes .amountsHash
  rv_run code' 86 108
  refine (?rounds : Leads p lib _ (Reached (coreRV64AmountsHashBase + 108#64) fun u out =>
    Buffered out (r 2 - 176#64) (vs.flatMap Codec.encode) ∧
      Changes (roundRanges (r 2 - 192#64)) h1 out ∧
      u 2 = r 2 - 192#64 ∧ u 9 = r 2 - 176#64 ∧ u 20 = r 10 ∧ u 21 = cell ∧
      Keeps idle u r)).bind ?finish
  case rounds =>
    cases vs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil]
        exact prior
      all_goals rv_fact
    | cons v vs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := offsets_apart (a := b) (i := 40 * (v :: vs).length) (j := 0)
          (by rw [List.length_cons]; omega) (by omega) (by decide)
        rw [BitVec.add_zero] at far
        exact (far yes).elim
      have rounds : ∀ u : Nat → Word, u 2 = r 2 - 192#64 → u 8 = b →
          u 9 = r 2 - 192#64 + 16#64 →
          u 18 = b + BitVec.ofNat 64 (40 * (v :: vs).length) → u 19 = r 2 - 192#64 + 8#64 →
          u 20 = r 10 → u 21 = cell → Keeps idle u r →
          Leads p lib ⟨coreRV64AmountsHashBase + 86#64, u, h1⟩
            (Reached (coreRV64AmountsHashBase + 108#64) fun w out =>
              Buffered out (r 2 - 176#64) ((v :: vs).flatMap Codec.encode) ∧
                Changes (roundRanges (r 2 - 192#64)) h1 out ∧
                w 2 = r 2 - 192#64 ∧ w 9 = r 2 - 176#64 ∧ w 20 = r 10 ∧ w 21 = cell ∧
                Keeps idle w r) := by
        intro u u2 u8 u9 u18 u19 u20 u21 kept'
        have start : Buffered h1 (r 2 - 192#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
          exact prior
        have room192 : Owned p.readable p.writable 16 (r 2 - 192#64 - 4096#64, 4288) := by region
        have far : Apart (r 2 - 192#64 - 4096#64, 4288) (b, 40 * (v :: vs).length) := by region
        refine (amountsLoop cover keep codes hasher room192 records far values1 (by omega) start
          (by simp only [List.length_nil]; omega) u2 u8 u9 u18 u19).mono fun t h => ?_
        obtain ⟨at_, hashed, changes, keeps⟩ := h
        refine ⟨at_, ?_, changes, (keeps 2 (by decide)).trans u2, ?_,
          (keeps 20 (by decide)).trans u20, (keeps 21 (by decide)).trans u21, fun j mem =>
          (keeps j ((show idle ⊆ loopKept by decide) mem)).trans (kept' j mem)⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at hashed
          simpa only [subLiteral] using hashed
        · rw [keeps 9 (by decide), u9]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
      rv_run code' 86 108
      refine rounds _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  case finish =>
    rintro ⟨_, u, out⟩ ⟨at_, hashed, changes, u2, u9, u20, u21, kept'⟩
    dsimp only at at_ hashed changes u2 u9 u20 u21 kept'
    subst at_
    have frozen := roundFrozen (by region : Owned p.readable p.writable 16
      (r 2 - 192#64 - 4096#64, 4288)) changes
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .amountsHash
    rv_run code' 86 108
    rv_call leads_clear fns (n := 32) (be := 8) with q h2 changes2 zeros
    have hashed := buffered_across hashed changes2 (by region)
    have code' := codes .amountsHash
    rv_run code' 86 108
    rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
      (prior := by simp only [subLiteral] at hashed ⊢; exact hashed)
      with q h3 changes3 digest
    have code' := codes .amountsHash
    rv_run code' 86 108
    rv_run code' 86 108
    rv_return
    refine ⟨by rv_fact, ?_⟩
    rw [encode_amounts]
    exact digest

end BtcLean.Impl.ISA.RV64.Chain
