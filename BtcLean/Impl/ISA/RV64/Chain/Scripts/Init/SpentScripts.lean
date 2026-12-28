import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Objects.Steady
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The hash over the spent scripts in Core on RV64

  `GetSpentScriptsSHA256` hashes the script of every spent output, with its
  compact size. The vector and the blocks of the scripts are in writable memory.

  Checked claims:
  * `leads_spentScriptsHash`: the function stores the SHA-256 of all scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Sha (Buffered)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell a b sp stop : Word}
  {m heap : Memory} {r u : Nat → Word} {pre : List UInt8} {out : List UInt8 × Word}
  {outs rest : List (List UInt8 × Word)} {scripts : List Script}

/-- The stack of the loop: the called functions and the hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4096#64, 4096), (sp, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [2, 9, 18, 20, 21, 22, 3, 4, 23, 24, 25, 26, 27]

/-- The saved registers that the function does not use. -/
private abbrev idle : List Nat := [3, 4, 23, 24, 25, 26, 27]

/-- The record at `a` with a script, apart from the stack of the loop. -/
private structure Record (p : Permissions) (sp a : Word) (out : List UInt8 × Word)
    (m : Memory) : Prop where
  object : Owned p.readable p.writable 8 (a + 8#64, 32)
  size : readLE m (a + 36#64) 4 =
    BitVec.ofNat 64 (if out.1.length ≤ 28 then out.1.length else out.1.length + 29)
  place : (out.1.length ≤ 28 ∧ out.2 = a + 8#64) ∨ 28 < out.1.length ∧
    readLE m (a + 8#64) 8 = out.2 ∧ Owned p.readable p.writable 1 (out.2, out.1.length)
  small : out.1.length + 29 < 2 ^ 32
  text : Spells out.2 out.1 m
  objectGap : Apart (sp - 4096#64, 4272) (a + 8#64, 32)
  dataGap : 28 < out.1.length → Apart (sp - 4096#64, 4272) (out.2, out.1.length)

private theorem roundPart : ∀ g ∈ roundRanges sp,
    Part g (sp - 4096#64, 4272) := by
  intro g mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> region

private theorem Record.textGap (h : Record p sp a out m) :
    Apart (sp - 4096#64, 4272) (out.2, out.1.length) := by
  rcases h.place with ⟨short, at_⟩ | ⟨long, -, -⟩
  · rw [at_]
    refine h.objectGap.mono_right ?_
    have part := part_slice (a := a + 8#64) (o := 0) (k := out.1.length) (n := 32) (by omega)
    rwa [BitVec.add_zero] at part
  · exact h.dataGap long

private theorem Record.across {rs : List (Word × Nat)} (h : Record p sp a out m)
    (changes : Changes rs m heap) (inside : ∀ g ∈ rs, Part g (sp - 4096#64, 4272)) :
    Record p sp a out heap := by
  have field : ∀ o k : Nat, o + k ≤ 32 →
      readLE heap (a + 8#64 + BitVec.ofNat 64 o) k =
        readLE m (a + 8#64 + BitVec.ofNat 64 o) k := fun o k fit =>
    changes.read fun _ mem =>
      ((h.objectGap.mono (inside _ mem)).mono_right (part_slice fit)).reads
  have size : readLE heap (a + 36#64) 4 = readLE m (a + 36#64) 4 := by
    rw [show a + 36#64 = a + 8#64 + BitVec.ofNat 64 28 by rw [BitVec.add_assoc]; rfl]
    exact field 28 4 (by omega)
  have pointer : readLE heap (a + 8#64) 8 = readLE m (a + 8#64) 8 := by
    have := field 0 8 (by omega)
    rwa [BitVec.add_zero] at this
  refine ⟨h.object, size.trans h.size, ?_, h.small, ?_, h.objectGap, h.dataGap⟩
  · rcases h.place with inline | ⟨long, ptr, own⟩
    · exact .inl inline
    · exact .inr ⟨long, pointer.trans ptr, own⟩
  · exact spells_across h.text changes rfl fun _ mem =>
      (h.textGap.mono (inside _ mem)).reads

private theorem roundFrozen (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4272))
    (changes : Changes (roundRanges sp) m heap) : Frozen p m heap := by
  refine Frozen.changes changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl
  · exact Owned.write (by region : Owned p.readable p.writable 16 (sp - 4096#64, 4096))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp, 104))

/-- The message of one script. -/
private def message (bytes : List UInt8) : List UInt8 :=
  CompactSize.encode (UInt64.ofNat bytes.length) ++ bytes

private theorem message_encode (s : Script) : Codec.encode s = message s.code.val := by
  change CompactSize.encode (UInt64.ofNat s.code.val.length) ++ encodeElems s.code.val = _
  rw [BtcLean.Packed.encodeElems_uint8, message]

private theorem encode_scripts : ∀ l : List Script,
    encodeElems l = (l.map (·.code.val)).flatMap message
  | [] => rfl
  | s :: l => by
    rw [List.map_cons, List.flatMap_cons, ← encode_scripts l, ← message_encode]
    rfl

/-- The end of a round: the next record. -/
private theorem roundEnd (code : Linked p CoreInitRV64.image heap) (u8 : u 8 = a + 8#64)
    (u20 : u 20 = stop) :
    Leads p lib ⟨coreRV64ScriptsHashBase + 102#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64ScriptsHashBase + 154#64
          else coreRV64ScriptsHashBase + 114#64) fun q after =>
        after = heap ∧ q 8 = a + 40#64 + 8#64 ∧ Keeps loopKept q u) := by
  have code' := code .scriptsHash
  rv_run code' 88 90 102 114 124 154
  refine .done ⟨?_, ?_⟩
  · dsimp only
    split <;> rfl
  dsimp only
  exact ⟨rfl, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The script bytes go to the hasher. -/
private theorem roundWrite (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4272))
    (row : Record p sp a out heap) (prior : Buffered heap sp pre)
    (small : pre.length + out.1.length < 2 ^ 64)
    (u2 : u 2 = sp) (u8 : u 8 = a + 8#64) (u18 : u 18 = sp) (u20 : u 20 = stop)
    (u19 : u 19 = out.2) (u12 : (u 12).setWidth 32 = BitVec.ofNat 32 out.1.length) :
    Leads p lib ⟨coreRV64ScriptsHashBase + 90#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64ScriptsHashBase + 154#64
          else coreRV64ScriptsHashBase + 114#64) fun q after =>
        Buffered after sp (pre ++ out.1) ∧ Changes (roundRanges sp) heap after ∧
          q 8 = a + 40#64 + 8#64 ∧ Keeps loopKept q u) := by
  have short := row.small
  have size : (u 12 <<< 32) >>> 32 = BitVec.ofNat 64 out.1.length := by
    have low : (u 12).toNat % 2 ^ 32 = out.1.length := by
      have := congrArg BitVec.toNat u12
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have shown : Shown p.readable 1 (out.2, out.1.length) := by
    rcases row.place with ⟨inline, at_⟩ | ⟨-, -, own⟩
    · rw [at_]
      have slice := shown_slice row.object.toShown (o := 0) (k := out.1.length) (by omega)
      rwa [BitVec.add_zero] at slice
    · exact own.toShown
  have one : Apart (sp - 4096#64, 4096) (out.2, out.1.length) :=
    row.textGap.mono (by region)
  have two : Apart (sp, 104) (out.2, out.1.length) := row.textGap.mono (by region)
  have code' := codes .scriptsHash
  rv_run code' 102
  rw [size]
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 1)
    (prior := by simp only [↓readPut]; exact prior)
    (text := by simp only [↓readPut]; exact row.text) (length := rfl)
    (small := small) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  refine (roundEnd (a := a) (stop := stop) codes (by rv_fact) (by rv_fact)).mono fun t h => ?_
  obtain ⟨at_, same, q8, keeps⟩ := h
  refine ⟨at_, ?_⟩
  rw [same]
  refine ⟨prior, changes, q8, fun j mem => (keeps j mem).trans ?_⟩
  have : Keeps loopKept q u := by rv_keeps
  exact this j mem

/-- The signed load of a size field with contents in a block is more than 28. -/
private theorem large_field {n : Nat} (long : 28 < n) (small : n + 29 < 2 ^ 32) :
    28 < ((BitVec.ofNat 32 (n + 29)).signExtend 64).toNat := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  omega

set_option maxRecDepth 65536 in
/-- One round: the length of the script and the script go to the hasher. -/
private theorem scriptsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4272))
    (row : Record p sp a out heap) (prior : Buffered heap sp pre)
    (small : pre.length + 9 + out.1.length < 2 ^ 64)
    (u2 : u 2 = sp) (u8 : u 8 = a + 8#64) (u9 : u 9 = 28#64) (u18 : u 18 = sp)
    (u20 : u 20 = stop) :
    Leads p lib ⟨coreRV64ScriptsHashBase + 114#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64ScriptsHashBase + 154#64
          else coreRV64ScriptsHashBase + 114#64) fun q after =>
        Buffered after sp (pre ++ message out.1) ∧ Changes (roundRanges sp) heap after ∧
          q 8 = a + 40#64 + 8#64 ∧ Keeps loopKept q u) := by
  have short := row.small
  have prefix_ : (CompactSize.encode (UInt64.ofNat out.1.length)).length ≤ 9 :=
    CompactSize.encode_length_le _
  have field : a + 8#64 + 28#64 = a + 36#64 := by rw [BitVec.add_assoc]; rfl
  have half : ∀ k : Nat, k < 2 ^ 32 → (word k).setWidth 32 = BitVec.ofNat 32 k := by
    intro k lt
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have back (y : BitVec 32) : (y.signExtend 64).setWidth 32 = y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true,
      Bool.true_and, show i < 64 by omega, ↓reduceIte]
  have less (y : Word) :
      (y + 18446744073709551587#64).setWidth 32 = y.setWidth 32 - 29#32 := by
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.sub_eq_add_neg]
    exact congrArg (y.setWidth 32 + ·) (by decide)
  have minus : BitVec.ofNat 32 (out.1.length + 29) - 29#32 = BitVec.ofNat 32 out.1.length := by
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have code' := codes .scriptsHash
  have object := row.object
  have size := row.size
  rcases row.place with ⟨inline, at_⟩ | ⟨long, pointer, -⟩
  · rw [ite_eq_left inline] at size
    have plain : (BitVec.ofNat 32 out.1.length).signExtend 64 =
        BitVec.ofNat 64 out.1.length := (signed_size (by omega)).1
    rv_run code' 88 90 102 114 124 154
    rw [half _ (by omega), plain]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [toNat_small (by omega)] at no
      exact absurd inline no
    rv_run code' 88 90 102 114 124 154
    rw [low_half_of_narrow (n := out.1.length) (half _ (by omega)) (by omega)]
    rv_call leads_hasherCount cover hasher (site := by constructor <;> rv_side)
      (prior := by simp only [↓readPut]; exact prior)
      (n := out.1.length) (size := by simp only [↓readPut])
      (small := by omega) with q h1 changes1 prior
    have changes : Changes (roundRanges sp) heap h1 := by region
    have row1 := row.across changes roundPart
    have object1 := row1.object
    have size1 := row1.size
    rw [ite_eq_left inline] at size1
    have code' := codes .scriptsHash
    have keeps : Keeps loopKept q u := by rv_keeps
    rv_run code' 88 90 102 114 124 154
    rw [half _ (by omega), plain]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [toNat_small (by omega)] at no
      exact absurd inline no
    rv_run code' 88 90 102 114 124 154
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none : out.1 = [] := by
        have := congrArg BitVec.toNat zero
        rw [toNat_small (by omega)] at this
        exact List.length_eq_zero_iff.mp this
      refine (roundEnd (a := a) (stop := stop) codes (by rv_fact) (by rv_fact)).mono
        fun t h => ?_
      obtain ⟨there, same, q8, kept⟩ := h
      refine ⟨there, ?_⟩
      rw [same]
      refine ⟨?_, changes, q8, fun j mem => (kept j mem).trans ?_⟩
      · rw [message, none, List.append_nil]
        rwa [none] at prior
      have : Keeps loopKept q u := keeps
      revert j mem
      change Keeps loopKept _ u
      rv_keeps
    · refine (roundWrite (a := a) (stop := stop) (out := out) cover keep codes hasher stack
        row1 prior (by rw [List.length_append]; omega) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rw [at_]; rv_fact) (by simp only [↓readPut]; exact half _ (by omega))).mono
        fun t h => ?_
      obtain ⟨there, hashed, changes', q8, kept⟩ := h
      refine ⟨there, ?_, changes.trans changes', q8, fun j mem => (kept j mem).trans ?_⟩
      · rw [message]
        simpa only [List.append_assoc] using hashed
      revert j mem
      change Keeps loopKept _ u
      rv_keeps
  · rw [ite_eq_right (by omega)] at size
    have large := large_field long short
    rv_run code' 88 90 102 114 124 154
    rw [half _ short]
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr large)) fun _ => ?_
    rv_run code' 88 90 102 114 124 154
    rv_run code' 88 90 102 114 124 154
    rw [low_half_of_narrow (n := out.1.length) (by simp only [back, less, minus])
      (by omega)]
    rv_call leads_hasherCount cover hasher (site := by constructor <;> rv_side)
      (prior := by simp only [↓readPut]; exact prior)
      (n := out.1.length) (size := by simp only [↓readPut])
      (small := by omega) with q h1 changes1 prior
    have changes : Changes (roundRanges sp) heap h1 := by region
    have row1 := row.across changes roundPart
    have object1 := row1.object
    have size1 := row1.size
    rw [ite_eq_right (by omega)] at size1
    have pointer1 : readLE h1 (a + 8#64) 8 = out.2 := by
      rcases row1.place with ⟨inline, -⟩ | ⟨-, pointer1, -⟩
      · omega
      · exact pointer1
    have code' := codes .scriptsHash
    have keeps : Keeps loopKept q u := by rv_keeps
    rv_run code' 88 90 102 114 124 154
    rw [half _ short]
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr large)) fun _ => ?_
    have value : (BitVec.ofNat 32 out.1.length).signExtend 64 ≠ 0#64 := by
      intro zero
      have := congrArg (BitVec.setWidth 32) zero
      rw [back, show (0#64).setWidth 32 = 0#32 from rfl] at this
      have := congrArg BitVec.toNat this
      rw [toNat_small32 (by omega)] at this
      change out.1.length = 0 at this
      omega
    rv_run code' 88 90 102 114 124 154
    rw [less, back, minus]
    refine leads_branch (fun zero => absurd zero value) fun _ => ?_
    rv_run code' 88 90 102 114 124 154
    refine (roundWrite (a := a) (stop := stop) (out := out) cover keep codes hasher stack
      row1 prior (by rw [List.length_append]; omega) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by simp only [↓readPut, back])).mono fun t h => ?_
    obtain ⟨there, hashed, changes', q8, kept⟩ := h
    refine ⟨there, ?_, changes.trans changes', q8, fun j mem => (kept j mem).trans ?_⟩
    · rw [message]
      simpa only [List.append_assoc] using hashed
    revert j mem
    change Keeps loopKept _ u
    rv_keeps

/-- The room that the messages of the scripts take. -/
private def weight (l : List (List UInt8 × Word)) : Nat :=
  (l.map fun o => 9 + o.1.length).sum

private theorem scriptsLoop (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4272))
    (rows : ∀ j, ∀ lt : j < (out :: rest).length,
      Record p sp (a + BitVec.ofNat 64 (40 * j)) (out :: rest)[j] heap)
    (room : 40 * (out :: rest).length < 2 ^ 64) (prior : Buffered heap sp pre)
    (small : pre.length + weight (out :: rest) < 2 ^ 64) (u2 : u 2 = sp) (u8 : u 8 = a + 8#64)
    (u9 : u 9 = 28#64) (u18 : u 18 = sp)
    (u20 : u 20 = a + BitVec.ofNat 64 (40 * (out :: rest).length)) :
    Leads p lib ⟨coreRV64ScriptsHashBase + 114#64, u, heap⟩
      (Reached (coreRV64ScriptsHashBase + 154#64) fun q after =>
        Buffered after sp (pre ++ (out :: rest).flatMap fun o => message o.1) ∧
          Changes (roundRanges sp) heap after ∧ Keeps loopKept q u) := by
  induction rest generalizing out a pre u heap with
  | nil =>
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at small
    have row : Record p sp a out heap := by
      have h := rows 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at h
    refine (scriptsStep (stop := a + 40#64) cover keep codes hasher stack row prior
      (by omega) u2 u8 u9 u18 u20).mono fun t h => ?_
    obtain ⟨at_, hashed, changes, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, by simpa using hashed, changes, keeps⟩
  | cons next more ih =>
    have length : (out :: next :: more).length = more.length + 2 := rfl
    have length' : (next :: more).length = more.length + 1 := rfl
    have split : weight (out :: next :: more) = 9 + out.1.length + weight (next :: more) := by
      simp only [weight, List.map_cons, List.sum_cons]
    have row : Record p sp a out heap := by
      have h := rows 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at h
    refine (scriptsStep (stop := a + BitVec.ofNat 64 (40 * (out :: next :: more).length)) cover
      keep codes hasher stack row prior (by omega) u2 u8 u9 u18 u20).bind ?_
    rintro ⟨_, q, h⟩ ⟨at_, hashed, changes, q8, keeps⟩
    dsimp only at at_ hashed changes q8 keeps
    rw [ite_eq_right (offsets_apart (a := a) (i := 40 * (out :: next :: more).length) (j := 40)
      (by rw [length]; omega) room (by decide))] at at_
    subst at_
    have frozen := roundFrozen stack changes
    have tail : ∀ j, ∀ lt : j < (next :: more).length,
        Record p sp (a + 40#64 + BitVec.ofNat 64 (40 * j)) (next :: more)[j] h := by
      intro j lt
      have at_ : a + 40#64 + BitVec.ofNat 64 (40 * j) = a + BitVec.ofNat 64 (40 * (j + 1)) := by
        rw [BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add]
      rw [at_]
      exact (rows (j + 1) (Nat.succ_lt_succ lt)).across changes roundPart
    refine (ih (out := next) (a := a + 40#64) (u := q) (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (rows := tail)
      (room := by rw [length']; rw [length] at room; omega) (prior := hashed) (small := ?_)
      (u2 := ?_) (u8 := q8) (u9 := ?_) (u18 := ?_) (u20 := ?_)).mono fun t h => ?_
    · have prefix_ : (CompactSize.encode (UInt64.ofNat out.1.length)).length ≤ 9 :=
        CompactSize.encode_length_le _
      simp only [message, List.length_append]
      omega
    · rw [keeps 2 (by decide), u2]
    · rw [keeps 9 (by decide), u9]
    · rw [keeps 18 (by decide), u18]
    · rw [keeps 20 (by decide), u20, BitVec.add_assoc]
      exact next_rows
    · obtain ⟨at_, hashed, changes', keeps'⟩ := h
      refine ⟨at_, ?_, changes.trans changes', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

/-- The size field of a script has 32 bits, so a script of the outputs is short. -/
theorem OutputsAt.script_short (outputs : OutputsAt p H b outs m) (j : Nat) (lt : j < outs.length) :
    outs[j].1.length + 29 < 2 ^ 32 := by
  have row := outputs.rows j lt
  by_cases long : outs[j].1.length ≤ 28
  · omega
  have inside : (outs[j].2, outs[j].1.length) ∈
      outs.flatMap fun o => scriptBlock o.2 o.1.length := by
    refine List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, ?_⟩
    rw [scriptBlock, ite_eq_right long]
    exact List.mem_singleton_self _
  have field := row.size
  rw [ite_eq_right long] at field
  have low := four_lt m (b + BitVec.ofNat 64 (40 * j + 8) + 28#64)
  rw [field, BitVec.toNat_ofNat] at low
  have wrap := row.wrap
  have far : Apart (b, 40 * outs.length) (outs[j].2, outs[j].1.length) :=
    List.rel_of_pairwise_cons outputs.gaps inside
  have first : Hits (b, 40 * outs.length) b := by
    change (b - b).toNat < 40 * outs.length
    rw [BitVec.sub_self]
    change 0 < 40 * outs.length
    omega
  have later : Hits (b, 40 * outs.length) (b + 29#64) := by
    change (b + 29#64 - b).toNat < 40 * outs.length
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    change 29 < 40 * outs.length
    omega
  have one : ¬(b - outs[j].2).toNat < outs[j].1.length := far _ first
  have two : ¬(b + 29#64 - outs[j].2).toNat < outs[j].1.length := far _ later
  have : outs[j].1.length < 2 ^ 64 - 29 := by
    apply Nat.lt_of_not_le
    intro huge
    bv_omega
  omega

/-- The records of the outputs, apart from the stack of the function. -/
private theorem records (outputs : OutputsAt p H b outs m)
    (off : ∀ g ∈ outputRanges b outs, Apart (sp - 4096#64, 4272) g) :
    ∀ j, ∀ lt : j < outs.length, Record p sp (b + BitVec.ofNat 64 (40 * j)) outs[j] m := by
  intro j lt
  have row := outputs.rows j lt
  have count : 40 * outs.length ≤ largeLimit := outputs.small
  have at_ : b + BitVec.ofNat 64 (40 * j) + 8#64 = b + BitVec.ofNat 64 (40 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have part : Part (b + BitVec.ofNat 64 (40 * j + 8), 32) (b, 40 * outs.length) :=
    part_slice (by omega)
  have whole : Apart (sp - 4096#64, 4272) (b, 40 * outs.length) :=
    (off _ (.head _)).mono (by region)
  have object : Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (40 * j + 8), 32) := by
    have slice := owned_slice outputs.own (o := 40 * j + 8) (k := 32) (by omega)
    refine ⟨⟨?_, slice.read⟩, slice.write⟩
    have word8 : b.toNat % 8 = 0 := outputs.own.aligned
    change (b + BitVec.ofNat 64 (40 * j + 8)).toNat % 8 = 0
    have : largeLimit = 268435456 := rfl
    rw [BitVec.toNat_add, toNat_small (by omega)]
    omega
  have inside : 28 < outs[j].1.length → (outs[j].2, outs[j].1.length) ∈
      outs.flatMap fun o => scriptBlock o.2 o.1.length := by
    intro long
    refine List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, ?_⟩
    rw [scriptBlock, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  have block : 28 < outs[j].1.length →
      (outs[j].2, outs[j].1.length) ∈ outputRanges b outs :=
    fun long => List.mem_cons_of_mem _ (inside long)
  have small := outputs.script_short j lt
  refine ⟨at_ ▸ object, ?_, ?_, small, row.same, at_ ▸ whole.mono_right part,
    fun long => (off _ (block long)).mono (by region)⟩
  · rw [show b + BitVec.ofNat 64 (40 * j) + 36#64 =
      b + BitVec.ofNat 64 (40 * j + 8) + 28#64 by rw [← at_, BitVec.add_assoc (_ + _)]; rfl]
    exact row.size
  · rcases row.place with ⟨inline, same⟩ | ⟨long, pointer, own, -⟩
    · exact .inl ⟨inline, same.trans at_.symm⟩
    · exact .inr ⟨long, at_ ▸ pointer, own⟩

set_option maxRecDepth 65536 in
/-- `GetSpentScriptsSHA256` stores at A0 the SHA-256 of the scripts of the
outputs in the vector at A1, each with its compact size. -/
theorem leads_spentScriptsHash (host : Host p lib cell m)
    (codes : Linked p CoreInitRV64.image m) (cover : lib.Covers (CoreSha.library p))
    (hasher : Linked p hasherImage m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (header : Owned p.readable p.writable 8 (r 11, 16)) (first : readLE m (r 11) 8 = b)
    (last : readLE m (r 11 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length))
    (outputs : OutputsAt p H b outs m) (same : outs.map Prod.fst = scripts.map (·.code.val))
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4272#64, 4272) (r 10, 32))
    (headerGap : Apart (r 2 - 4272#64, 4272) (r 11, 16))
    (off : ∀ g ∈ outputRanges b outs, Apart (r 2 - 4272#64, 4272) g) :
    Leads p lib ⟨coreRV64ScriptsHashBase, r, m⟩
      (Returned ⟨coreRV64ScriptsHashBase, r, m⟩ [(r 10, 32), (r 2 - 4272#64, 4272)]
        fun q heap => q 10 = r 10 ∧ Spells (r 10) (Sha256.sha256 (encodeElems scripts)) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  have count : 40 * outs.length ≤ largeLimit := outputs.small
  have limit : largeLimit = 268435456 := rfl
  have all := records (sp := r 2 - 176#64) outputs (b := b) (outs := outs) (by
    intro g mem
    rw [show r 2 - 176#64 - 4096#64 = r 2 - 4272#64 by rw [BitVec.sub_sub]; rfl]
    exact off g mem)
  have total : weight outs < 2 ^ 64 := by
    have bound : ∀ (l : List (List UInt8 × Word)), (∀ o ∈ l, o.1.length < 2 ^ 32) →
        weight l ≤ l.length * (9 + 2 ^ 32) := by
      intro l
      induction l with
      | nil => exact fun _ => Nat.zero_le _
      | cons x l ih =>
        intro short
        have head := short x (.head _)
        have tail := ih fun o mem => short o (.tail _ mem)
        simp only [weight, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
          Nat.one_mul] at tail ⊢
        omega
    have short : ∀ o ∈ outs, o.1.length < 2 ^ 32 := by
      intro o mem
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 29) (all j lt).small
    refine Nat.lt_of_le_of_lt (bound outs short) ?_
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (show outs.length ≤ 268435456 by omega)) (by decide)
  have result : encodeElems scripts = outs.flatMap fun o => message o.1 := by
    rw [encode_scripts, ← same, List.flatMap_map]
  have code' := codes .scriptsHash
  rv_run code' 88 90 102 114 124 154
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q h1 changes1 prior
  have kept : Changes [(r 2 - 4272#64, 4272)] m h1 := by region
  have first1 : readLE h1 (r 11) 8 = b := (kept.read (by region)).trans first
  have last1 : readLE h1 (r 11 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) :=
    (kept.read (by region)).trans last
  have all1 : ∀ j, ∀ lt : j < outs.length,
      Record p (r 2 - 176#64) (b + BitVec.ofNat 64 (40 * j)) outs[j] h1 := by
    intro j lt
    refine (all j lt).across kept fun g mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    region
  have code' := codes .scriptsHash
  rv_run code' 88 90 102 114 124 154
  refine (?rounds : Leads p lib _ (Reached (coreRV64ScriptsHashBase + 154#64) fun u out =>
    Buffered out (r 2 - 176#64) (outs.flatMap fun o => message o.1) ∧
      Changes (roundRanges (r 2 - 176#64)) h1 out ∧
      u 2 = r 2 - 176#64 ∧ u 18 = r 2 - 176#64 ∧ u 21 = r 10 ∧ u 22 = cell ∧
      Keeps idle u r)).bind ?finish
  case rounds =>
    cases outs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil]
        exact prior
      all_goals rv_fact
    | cons o os =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := offsets_apart (a := b) (i := 40 * (o :: os).length) (j := 0)
          (by rw [List.length_cons]; omega) (by omega) (by decide)
        rw [BitVec.add_zero] at far
        exact (far yes).elim
      have rounds : ∀ u : Nat → Word, u 2 = r 2 - 176#64 → u 8 = b + 8#64 → u 9 = 28#64 →
          u 18 = r 2 - 176#64 → u 20 = b + BitVec.ofNat 64 (40 * (o :: os).length) →
          u 21 = r 10 → u 22 = cell → Keeps idle u r →
          Leads p lib ⟨coreRV64ScriptsHashBase + 114#64, u, h1⟩
            (Reached (coreRV64ScriptsHashBase + 154#64) fun w out =>
              Buffered out (r 2 - 176#64) ((o :: os).flatMap fun o => message o.1) ∧
                Changes (roundRanges (r 2 - 176#64)) h1 out ∧
                w 2 = r 2 - 176#64 ∧ w 18 = r 2 - 176#64 ∧ w 21 = r 10 ∧ w 22 = cell ∧
                Keeps idle w r) := by
        intro u u2 u8 u9 u18 u20 u21 u22 kept'
        have start : Buffered h1 (r 2 - 176#64) [] := by
          simp only [subLiteral]
          exact prior
        have room176 : Owned p.readable p.writable 16 (r 2 - 176#64 - 4096#64, 4272) := by
          region
        refine (scriptsLoop cover keep codes hasher room176 all1 (by omega) start
          (by simp only [List.length_nil]; omega) u2 u8 u9 u18 u20).mono fun t h => ?_
        obtain ⟨at_, hashed, changes, keeps⟩ := h
        exact ⟨at_, by simpa using hashed, changes, (keeps 2 (by decide)).trans u2,
          (keeps 18 (by decide)).trans u18, (keeps 21 (by decide)).trans u21,
          (keeps 22 (by decide)).trans u22, fun j mem =>
            (keeps j ((show idle ⊆ loopKept by decide) mem)).trans (kept' j mem)⟩
      rv_run code' 88 90 102 114 124 154
      refine rounds _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  case finish =>
    rintro ⟨_, u, out⟩ ⟨at_, hashed, changes, u2, u18, u21, u22, kept'⟩
    dsimp only at at_ hashed changes u2 u18 u21 u22 kept'
    subst at_
    have frozen := roundFrozen (by region : Owned p.readable p.writable 16
      (r 2 - 176#64 - 4096#64, 4272)) changes
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .scriptsHash
    rv_run code' 88 90 102 114 124 154
    rv_call leads_clear fns (n := 32) (be := 8) with q h2 changes2 zeros
    have hashed := buffered_across hashed changes2 (by region)
    have code' := codes .scriptsHash
    rv_run code' 88 90 102 114 124 154
    rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
      (prior := by simp only [subLiteral] at hashed ⊢; exact hashed)
      with q h3 changes3 digest
    have code' := codes .scriptsHash
    rv_run code' 88 90 102 114 124 154
    rv_run code' 88 90 102 114 124 154
    rv_return
    refine ⟨by rv_fact, ?_⟩
    rw [result]
    exact digest

end BtcLean.Impl.ISA.RV64.Chain
