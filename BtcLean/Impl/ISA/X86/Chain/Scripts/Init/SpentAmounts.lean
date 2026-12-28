import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # The hash over the spent amounts in Core on x86-64

  `GetSpentAmountsSHA256` hashes the amount of every output in a vector. The
  records of the vector have 40 bytes and are in writable memory.

  Checked claims:
  * `leads_spentAmountsHash`: the function stores the SHA-256 of all amounts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize (Codec encodeElems encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Spells buffered_across spells_value changes_frozen next_rows
  offsets_apart owned_slice part_slice)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {fs a b sp : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {pre : List UInt8} {v : UInt64} {vs : List UInt64}
  {stop : Word}

/-- The stack of the loop: the called functions, the word for the amount and the
hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4104#64, 4104), (sp + 8#64, 8), (sp + 16#64, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [4, 5, 12, 13, 14, 15]

private theorem roundFrozen (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (changes : Changes (roundRanges sp) m heap) : Frozen (user p) m heap := by
  refine changes_frozen (p := user p) changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp - 4104#64, 4104))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 8#64, 8))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 16#64, 104))

private theorem encode_amounts : ∀ l : List UInt64, encodeElems l = l.flatMap Codec.encode
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, ← encode_amounts l]
    rfl

set_option maxRecDepth 65536 in
/-- One round: the amount goes to the hasher. -/
private theorem amountsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (own : Owned (reads p) (writes p) 8 (a, 40))
    (value : readLE heap a 8 = v.toBitVec) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 8 < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp) (u3 : u 3 = a)
    (u5 : u 5 = sp + 16#64) (u12 : u 12 = stop) (u14 : u 14 = sp + 8#64) :
    Leads p lib ⟨coreAMD64AmountsHashBase + 80#64, u, g, heap, fs⟩
      (Reached (if stop = a + 40#64 then coreAMD64AmountsHashBase + 113#64
          else coreAMD64AmountsHashBase + 80#64) fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode v) ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          q 3 = a + 40#64 ∧ Keeps loopKept q u) := by
  have width : (Codec.encode v).length = 8 := encodeBitVecLE_length 8 _
  have code' := codes .amountsHash
  x_run code' 113
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 8#64, 8), (sp - 8#64, 8)]) (by region)
        (by region))
    (text := spells_value (x := v) (by x_fact)) (length := width) (small := by omega)
    with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have code' := codes .amountsHash
  x_run code' 113
  have changes : Changes (roundRanges sp) heap h1 := by region
  refine .done ⟨by split <;> rfl, rfl, ?_⟩
  dsimp only
  exact ⟨prior, changes, roundFrozen stack changes, by x_fact, by x_fact, by x_keeps⟩

private theorem amountsLoop (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (own : Owned (reads p) (writes p) 8 (a, 40 * (v :: vs).length))
    (gap : Apart (sp - 4112#64, 4232) (a, 40 * (v :: vs).length))
    (values : ∀ j, ∀ lt : j < (v :: vs).length,
      readLE heap (a + BitVec.ofNat 64 (40 * j)) 8 = (v :: vs)[j].toBitVec)
    (room : 40 * (v :: vs).length < 2 ^ 64) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 8 * (v :: vs).length < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp)
    (u3 : u 3 = a) (u5 : u 5 = sp + 16#64)
    (u12 : u 12 = a + BitVec.ofNat 64 (40 * (v :: vs).length)) (u14 : u 14 = sp + 8#64) :
    Leads p lib ⟨coreAMD64AmountsHashBase + 80#64, u, g, heap, fs⟩
      (Reached (coreAMD64AmountsHashBase + 113#64) fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ (v :: vs).flatMap Codec.encode) ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          Keeps loopKept q u) := by
  induction vs generalizing v a pre u g heap with
  | nil =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at own gap u12 small
    have value : readLE heap a 8 = v.toBitVec := by
      have := values 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at this
    refine (amountsStep (stop := a + 40#64) cover keep codes hasher stack own value prior
      (by omega) df u4 u3 u5 u12 u14).mono fun t h => ?_
    obtain ⟨at_, tls, hashed, changes, frozen, forward, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, tls, by simpa using hashed, changes, frozen, forward, keeps⟩
  | cons w ws ih =>
    have length : (v :: w :: ws).length = ws.length + 2 := rfl
    have length' : (w :: ws).length = ws.length + 1 := rfl
    have value : readLE heap a 8 = v.toBitVec := by
      have := values 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at this
    have whole : (40 * (v :: w :: ws).length) = 40 * (w :: ws).length + 40 := by
      rw [length, length']
      omega
    have head : Owned (reads p) (writes p) 8 (a, 40) := by
      have slice := owned_slice own (o := 0) (k := 40) (by omega)
      rw [BitVec.add_zero] at slice
      exact ⟨⟨own.aligned, slice.read⟩, slice.write⟩
    have after : Part (a + 40#64, 40 * (w :: ws).length) (a, 40 * (v :: w :: ws).length) :=
      part_slice (o := 40) (by omega)
    have tail : Owned (reads p) (writes p) 8 (a + 40#64, 40 * (w :: ws).length) := by
      have slice := owned_slice own (o := 40) (k := 40 * (w :: ws).length) (by omega)
      refine ⟨⟨?_, slice.read⟩, slice.write⟩
      have word8 : a.toNat % 8 = 0 := own.aligned
      change (a + 40#64).toNat % 8 = 0
      rw [BitVec.toNat_add, show (40#64).toNat = 40 from rfl]
      omega
    have far : Apart (sp - 4112#64, 4232) (a + 40#64, 40 * (w :: ws).length) :=
      gap.mono_right after
    refine (amountsStep (stop := a + BitVec.ofNat 64 (40 * (v :: w :: ws).length)) cover keep
      codes hasher stack head value prior (by rw [length] at small; omega)
      df u4 u3 u5 u12 u14).bind ?_
    rintro ⟨_, q, g', heap', _⟩ ⟨at_, tls, hashed, changes, frozen, forward, q3, keeps⟩
    dsimp only at at_ tls hashed changes frozen forward q3 keeps
    rw [ite_eq_right (offsets_apart (a := a) (i := 40 * (v :: w :: ws).length) (j := 40)
      (by rw [length]; omega) room (by decide))] at at_
    subst at_
    subst tls
    have rest : ∀ j, ∀ lt : j < (w :: ws).length,
        readLE heap' (a + 40#64 + BitVec.ofNat 64 (40 * j)) 8 = (w :: ws)[j].toBitVec := by
      intro j lt
      have at_ : a + 40#64 + BitVec.ofNat 64 (40 * j) = a + BitVec.ofNat 64 (40 * (j + 1)) := by
        rw [BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add]
      have clear : Clear (roundRanges sp) (a + 40#64 + BitVec.ofNat 64 (40 * j)) 8 := by
        intro c mem
        have one : Part c (sp - 4112#64, 4232) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl <;> region
        exact ((far.mono one).mono_right (part_slice (o := 40 * j) (by omega))).reads
      rw [changes.read clear, at_]
      exact values (j + 1) (Nat.succ_lt_succ lt)
    refine (ih (v := w) (a := a + 40#64) (u := q) (g := g') (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (own := tail) (gap := far) (values := rest)
      (room := by rw [length']; rw [length] at room; omega) (prior := hashed)
      (small := ?_) (df := forward) (u4 := ?_) (u3 := q3) (u5 := ?_)
      (u12 := ?_) (u14 := ?_)).mono fun t h => ?_
    · have width : (Codec.encode v).length = 8 := encodeBitVecLE_length 8 _
      rw [length] at small
      rw [List.length_append, width, length']
      omega
    · rw [keeps 4 (by decide), u4]
    · rw [keeps 5 (by decide), u5]
    · rw [keeps 12 (by decide), u12, BitVec.add_assoc]
      exact next_rows
    · rw [keeps 14 (by decide), u14]
    · obtain ⟨at_, tls, hashed, changes', frozen', forward', keeps'⟩ := h
      refine ⟨at_, tls, ?_, changes.trans changes', frozen.trans frozen', forward', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

set_option maxRecDepth 65536 in
/-- `GetSpentAmountsSHA256` stores at RDI the SHA-256 of the amounts of the
outputs in the vector at RSI. -/
theorem leads_spentAmountsHash (host : Host p lib fs)
    (codes : Linked p CoreInitAMD64.image m) (cover : lib.Covers (CoreSha.library p))
    (hasher : Linked p hasherImage m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
    (top : Shown (reads p) 8 (r 4, 8))
    (header : Owned (reads p) (writes p) 8 (r 6, 16)) (first : readLE m (r 6) 8 = b)
    (last : readLE m (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (40 * vs.length))
    (records : Owned (reads p) (writes p) 8 (b, 40 * vs.length))
    (values : ∀ j, ∀ lt : j < vs.length,
      readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = vs[j].toBitVec)
    (count : vs.length < 2 ^ 31) (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4280#64, 4288) (r 7, 32))
    (headerGap : Apart (r 4 - 4280#64, 4288) (r 6, 16))
    (recordsGap : Apart (r 4 - 4280#64, 4288) (b, 40 * vs.length)) :
    Leads p lib ⟨coreAMD64AmountsHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64AmountsHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4280#64, 4280)] fun q heap => q 0 = r 7 ∧
          Spells (r 7) (Sha256.sha256 (encodeElems vs)) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  have code' := codes .amountsHash
  x_run code' 80 113
  x_clear heap changes zeros
  have code' := codes .amountsHash
  x_run code' 80 113
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q h1 changes1 prior
  have all : Changes [(r 4 - 4280#64, 4280)] m h1 := by region
  have first1 : readLE h1 (r 6) 8 = b := (all.read (by region)).trans first
  have last1 : readLE h1 (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (40 * vs.length) :=
    (all.read (by region)).trans last
  have values1 : ∀ j, ∀ lt : j < vs.length,
      readLE h1 (b + BitVec.ofNat 64 (40 * j)) 8 = vs[j].toBitVec := fun j lt =>
    (all.read (by region)).trans (values j lt)
  have code' := codes .amountsHash
  x_run code' 80 113
  refine (?rounds : Leads p lib _ (Reached (coreAMD64AmountsHashBase + 113#64) fs fun u out =>
    Buffered out (r 4 - 152#64) (vs.flatMap Codec.encode) ∧
      Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧ Forward u ∧
      u 4 = r 4 - 168#64 ∧ u 5 = r 4 - 152#64 ∧ u 13 = r 7 ∧ Keeps [15] u r)).bind ?finish
  case rounds =>
    cases vs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil] at prior ⊢
        exact prior
      all_goals x_fact
    | cons v vs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := offsets_apart (a := b) (i := 40 * (v :: vs).length) (j := 0)
          (by rw [List.length_cons]; omega) (by omega) (by decide)
        rw [BitVec.add_zero] at far
        exact (far yes).elim
      have rounds : ∀ (u : Nat → Word) (g : Flags), Forward u → u 4 = r 4 - 168#64 →
          u 3 = b → u 5 = r 4 - 168#64 + 16#64 →
          u 12 = b + BitVec.ofNat 64 (40 * (v :: vs).length) → u 14 = r 4 - 168#64 + 8#64 →
          u 13 = r 7 → Keeps [15] u r →
          Leads p lib ⟨coreAMD64AmountsHashBase + 80#64, u, g, h1, fs⟩
            (Reached (coreAMD64AmountsHashBase + 113#64) fs fun w out =>
              Buffered out (r 4 - 152#64) ((v :: vs).flatMap Codec.encode) ∧
                Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧
                Forward w ∧ w 4 = r 4 - 168#64 ∧ w 5 = r 4 - 152#64 ∧ w 13 = r 7 ∧
                Keeps [15] w r) := by
        intro u g forward u4 u3 u5 u12 u14 u13 kept
        have start : Buffered h1 (r 4 - 168#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc] at prior ⊢
          exact prior
        have room168 : Owned (reads p) (writes p) 16 (r 4 - 168#64 - 4112#64, 4232) := by region
        have far : Apart (r 4 - 168#64 - 4112#64, 4232) (b, 40 * (v :: vs).length) := by region
        refine (amountsLoop cover keep codes hasher room168 records far values1 (by omega) start
          (by simp only [List.length_nil]; omega) forward u4 u3 u5 u12 u14).mono fun t h => ?_
        obtain ⟨at_, tls, hashed, changes, frozen, forward', keeps⟩ := h
        refine ⟨at_, tls, ?_, changes, frozen, forward', (keeps 4 (by decide)).trans u4, ?_,
          (keeps 13 (by decide)).trans u13, fun j mem => ?_⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at hashed ⊢
          exact hashed
        · rw [keeps 5 (by decide), u5]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
        · obtain rfl := List.mem_singleton.mp mem
          exact (keeps 15 (by decide)).trans (kept 15 (by decide))
      have code' := codes .amountsHash
      x_run code' 80 113
      refine rounds _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> x_fact
  case finish =>
    rintro ⟨_, u, g, out, _⟩ ⟨at_, tls, hashed, changes, frozen, forward, u4, u5, u13, kept⟩
    dsimp only at at_ tls hashed changes frozen forward u4 u5 u13 kept
    subst at_
    subst tls
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .amountsHash
    x_run code' 80 113
    x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
      (prior := by
        simp only [↓readPut, subLiteral] at hashed ⊢
        exact buffered_across hashed (rs := [(r 7, 32), (r 4 - 176#64, 8)]) (by region)
          (by region))
      with q h3 changes3 digest
    have code' := codes .amountsHash
    x_run code' 80 113
    x_run code' 80 113
    x_return
    refine ⟨by x_fact, ?_⟩
    rw [encode_amounts]
    exact digest

end BtcLean.Impl.ISA.X86.Chain
