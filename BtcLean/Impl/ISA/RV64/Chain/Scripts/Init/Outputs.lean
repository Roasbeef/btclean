import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The hash over the outputs in Core on RV64

  `GetOutputsSHA256` hashes the amount and the script of every output.

  Checked claims:
  * `leads_outputsHash`: the function stores the SHA-256 of all outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {cell a sp dst data : Word} {m m0 heap : Memory}
  {r u : Nat → Word} {pre code : List UInt8} {x : TxOut} {xs : List TxOut} {stop : Word}
  {n : Nat}

/-- The stack of the loop: the called functions, the word for the amount and the
hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4096#64, 4096), (sp + 8#64, 8), (sp + 16#64, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [2, 9, 18, 19, 20, 21, 22, 3, 4, 23, 24, 25, 26, 27]

/-- The saved registers that the function does not use. -/
private abbrev idle : List Nat := [3, 4, 23, 24, 25, 26, 27]

private theorem roundFrozen (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (changes : Changes (roundRanges sp) m heap) : Frozen p m heap := by
  have top : Span p.writable (sp - 4096#64) 4288 := stack.write
  refine Frozen.changes changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned p.readable p.writable 16 (sp - 4096#64, 4096))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp + 8#64, 8))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp + 16#64, 104))

/-- The message of one output. -/
private def message (x : TxOut) : List UInt8 :=
  Codec.encode x.value ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
    x.scriptPubKey.code.val

private theorem message_encode (x : TxOut) : Codec.encode x = message x := by
  change Codec.encode x.value ++ (CompactSize.encode
    (UInt64.ofNat x.scriptPubKey.code.val.length) ++
      encodeElems x.scriptPubKey.code.val) = _
  rw [BtcLean.Packed.encodeElems_uint8, message, List.append_assoc]

private theorem encode_outputs : ∀ l : List TxOut, encodeElems l = l.flatMap message
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, ← encode_outputs l, ← message_encode]
    rfl

/-- The end of a round: the next record. -/
private theorem roundEnd (code : Linked p CoreInitRV64.image heap) (u8 : u 8 = a)
    (u19 : u 19 = stop) :
    Leads p lib ⟨coreRV64OutputsHashBase + 108#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
          else coreRV64OutputsHashBase + 116#64) fun q out =>
        out = heap ∧ q 8 = a + 40#64 ∧ Keeps loopKept q u) := by
  have code' := code .outputsHash
  rv_run code' 116 166
  refine .done ⟨rfl, ?_⟩
  dsimp only
  exact ⟨rfl, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The script bytes go to the hasher. -/
private theorem roundWrite (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (prior : Buffered heap (sp + 16#64) pre) (text : Spells data code heap)
    (src : Shown p.readable 1 (data, code.length))
    (one : Apart (sp - 4096#64, 4096) (data, code.length))
    (two : Apart (sp + 16#64, 104) (data, code.length))
    (small : pre.length + code.length < 2 ^ 64) (short : code.length < 2 ^ 31)
    (u2 : u 2 = sp) (u8 : u 8 = a) (u9 : u 9 = sp + 16#64) (u19 : u 19 = stop)
    (u11 : u 11 = data) (u12 : (u 12).setWidth 32 = BitVec.ofNat 32 code.length) :
    Leads p lib ⟨coreRV64OutputsHashBase + 98#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
          else coreRV64OutputsHashBase + 116#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ code) ∧ Changes (roundRanges sp) heap out ∧
          Frozen p heap out ∧ q 8 = a + 40#64 ∧ Keeps loopKept q u) := by
  have size : (u 12 <<< 32) >>> 32 = BitVec.ofNat 64 code.length := by
    have low : (u 12).toNat % 2 ^ 32 = code.length := by
      have := congrArg BitVec.toNat u12
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have code' := codes .outputsHash
  rv_run code' 108
  rw [size]
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 1)
    (prior := by simp only [↓readPut]; exact prior)
    (text := by simp only [↓readPut]; exact text) (length := rfl)
    (small := small) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  refine (roundEnd (a := a) (stop := stop) codes (by rv_fact) (by rv_fact)).mono fun t h => ?_
  obtain ⟨at_, same, q8, keeps⟩ := h
  refine ⟨at_, ?_⟩
  rw [same]
  refine ⟨prior, changes, roundFrozen stack changes, q8, fun j mem => (keeps j mem).trans ?_⟩
  have : Keeps loopKept q u := by rv_keeps
  exact this j mem

/-- The two shifts keep the low half of a register. -/
private theorem low_half {v : Word} {n : Nat} (h : v.setWidth 32 = BitVec.ofNat 32 n)
    (small : n < 2 ^ 32) : (v <<< 32) >>> 32 = BitVec.ofNat 64 n := by
  have low : v.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- The length of the script and the script go to the hasher. -/
private theorem roundScript (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288)) (row : OutputAt p a x heap)
    (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 9 + x.scriptPubKey.code.val.length < 2 ^ 64)
    (u2 : u 2 = sp) (u8 : u 8 = a) (u9 : u 9 = sp + 16#64) (u18 : u 18 = 28#64)
    (u19 : u 19 = stop)
    (u11 : (u 11).setWidth 32 = BitVec.ofNat 32 x.scriptPubKey.code.val.length) :
    Leads p lib ⟨coreRV64OutputsHashBase + 138#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
          else coreRV64OutputsHashBase + 116#64) fun q out =>
        Buffered out (sp + 16#64)
            (pre ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
              x.scriptPubKey.code.val) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 40#64 ∧
          Keeps loopKept q u) := by
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  obtain ⟨data, stored, ⟨⟨textShown, textFixed⟩, _, text⟩⟩ := script.stored
  have short := script.small
  have prefix_ : (CompactSize.encode
      (UInt64.ofNat x.scriptPubKey.code.val.length)).length ≤ 9 :=
    CompactSize.encode_length_le _
  have size := low_half u11 (by omega)
  have code' := codes .outputsHash
  rv_run code' 98 108 116 138 166
  rw [size]
  rv_call leads_hasherCount cover hasher (site := by constructor <;> rv_side)
    (prior := by simp only [↓readPut]; exact prior)
    (n := x.scriptPubKey.code.val.length) (size := by simp only [↓readPut])
    (small := by omega) with q h1 changes1 prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  have frozen := roundFrozen stack changes
  have text : Spells data x.scriptPubKey.code.val h1 := fun i lt =>
    (textFixed |> fun fixed => (frozen _ (fixed _ (hits_offset lt))).trans (text i lt))
  have keeps : Keeps loopKept q u := by rv_keeps
  have code' := codes .outputsHash
  have field : readLE h1 (a + 36#64) 4 = readLE heap (a + 36#64) 4 := by
    have := (Given.mk shown fixed : Given p 8 (a, 40)).field frozen 36 4 (by decide)
    exact this
  have whole : readLE h1 (a + 8#64) 8 = readLE heap (a + 8#64) 8 :=
    (Given.mk shown fixed : Given p 8 (a, 40)).field frozen 8 8 (by decide)
  unfold Storage at stored
  rw [show a + 8#64 + 28 = a + 36#64 by rw [BitVec.add_assoc]; rfl] at stored
  have total : (pre ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length)).length +
      x.scriptPubKey.code.val.length < 2 ^ 64 := by
    rw [List.length_append]
    omega
  have one : Apart (sp - 4096#64, 4096) (data, x.scriptPubKey.code.val.length) := by region
  have two : Apart (sp + 16#64, 104) (data, x.scriptPubKey.code.val.length) := by region
  have half : (word x.scriptPubKey.code.val.length).setWidth 32 =
      BitVec.ofNat 32 x.scriptPubKey.code.val.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have zeroLength : BitVec.ofNat 64 x.scriptPubKey.code.val.length = 0#64 →
      x.scriptPubKey.code.val = [] := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [toNat_small (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  have skip : x.scriptPubKey.code.val = [] → ∀ {v : Nat → Word}, v 8 = a → v 19 = stop →
      Keeps loopKept v u →
      Leads p lib ⟨coreRV64OutputsHashBase + 108#64, v, h1⟩
        (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
            else coreRV64OutputsHashBase + 116#64) fun q out =>
          Buffered out (sp + 16#64)
              (pre ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
                x.scriptPubKey.code.val) ∧
            Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 40#64 ∧
            Keeps loopKept q u) := by
    intro none v v8 v19 kept
    refine (roundEnd (a := a) (stop := stop) codes v8 v19).mono fun t h => ?_
    obtain ⟨at_, same, q8, kept'⟩ := h
    refine ⟨at_, ?_⟩
    rw [same]
    refine ⟨?_, changes, frozen, q8, fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [none, List.append_nil]
    rwa [none] at prior
  have send : ∀ {v : Nat → Word}, v 2 = sp → v 8 = a → v 9 = sp + 16#64 → v 19 = stop →
      v 11 = data → (v 12).setWidth 32 = BitVec.ofNat 32 x.scriptPubKey.code.val.length →
      Keeps loopKept v u →
      Leads p lib ⟨coreRV64OutputsHashBase + 98#64, v, h1⟩
        (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
            else coreRV64OutputsHashBase + 116#64) fun q out =>
          Buffered out (sp + 16#64)
              (pre ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
                x.scriptPubKey.code.val) ∧
            Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 40#64 ∧
            Keeps loopKept q u) := by
    intro v v2 v8 v9 v19 v11 v12 kept
    refine (roundWrite (a := a) (stop := stop) (data := data) cover keep codes hasher stack
      prior text textShown one two total short v2 v8 v9 v19 v11 v12).mono fun t h => ?_
    obtain ⟨at_, message, changes', frozen', q8, kept'⟩ := h
    exact ⟨at_, message, changes.trans changes', frozen.trans frozen', q8,
      fun j mem => (kept' j mem).trans (kept j mem)⟩
  rcases stored with ⟨size, inline, at_⟩ | ⟨size, at_⟩
  · have size1 : readLE h1 (a + 36#64) 4 = BitVec.ofNat 64 x.scriptPubKey.code.val.length :=
      field.trans size
    rv_run code' 98 108 116 138 166
    rw [half, (size_field short).1]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [toNat_small (by omega)] at no
      exact absurd inline no
    rv_run code' 98 108 116 138 166
    refine leads_branch (fun zero => ?_) fun more => ?_
    · exact skip (zeroLength zero) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rv_run code' 98 108 116 138 166
      exact send (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by simp only [↓readPut]; exact at_) (by simp only [↓readPut]; exact half)
        (by rv_keeps)
  · have size1 : readLE h1 (a + 36#64) 4 =
        BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29) := field.trans size
    have ptr1 : readLE h1 (a + 8#64) 8 = data := whole.trans at_
    have more29 : (word (x.scriptPubKey.code.val.length + 29)).setWidth 32 =
        BitVec.ofNat 32 (x.scriptPubKey.code.val.length + 29) := by
      apply BitVec.eq_of_toNat_eq
      simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rv_run code' 98 108 116 138 166
    rw [more29]
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr (size_field short).2.1))
      fun _ => ?_
    rv_run code' 98 108 116 138 166
    have less (y : Word) :
        (y + 18446744073709551587#64).setWidth 32 = y.setWidth 32 - 29#32 := by
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.sub_eq_add_neg]
      exact congrArg (y.setWidth 32 + ·) (by decide)
    simp only [less, (size_field short).2.2, (size_field short).1]
    refine leads_branch (fun zero => ?_) fun more => ?_
    · exact skip (zeroLength zero) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rv_run code' 98 108 116 138 166
      exact send (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by simp only [↓readPut]; exact half) (by rv_keeps)

set_option maxRecDepth 65536 in
/-- One round: the amount, the length of the script and the script go to the
hasher. -/
private theorem outputsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288)) (row : OutputAt p a x heap)
    (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 17 + x.scriptPubKey.code.val.length < 2 ^ 64)
    (u2 : u 2 = sp) (u8 : u 8 = a) (u9 : u 9 = sp + 16#64) (u18 : u 18 = 28#64)
    (u19 : u 19 = stop) (u20 : u 20 = sp + 8#64) :
    Leads p lib ⟨coreRV64OutputsHashBase + 116#64, u, heap⟩
      (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
          else coreRV64OutputsHashBase + 116#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ message x) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 40#64 ∧
          Keeps loopKept q u) := by
  have row' := row
  obtain ⟨⟨shown, fixed⟩, value, script⟩ := row
  have short := script.small
  obtain ⟨data, stored, -⟩ := script.stored
  have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
  have code' := codes .outputsHash
  rv_run code' 98 108 116 138 166
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 8#64, 8)]) (by rv_fact) (by region))
    (text := spells_value (x := x.value) (by rv_fact)) (length := width) (small := by omega)
    with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  have frozen := roundFrozen stack changes
  have field : readLE h1 (a + 36#64) 4 = readLE heap (a + 36#64) 4 :=
    (Given.mk shown fixed : Given p 8 (a, 40)).field frozen 36 4 (by decide)
  have rest : ∀ {v : Nat → Word},
      (v 11).setWidth 32 = BitVec.ofNat 32 x.scriptPubKey.code.val.length →
      v 2 = sp → v 8 = a → v 9 = sp + 16#64 → v 18 = 28#64 → v 19 = stop →
      Keeps loopKept v u →
      Leads p lib ⟨coreRV64OutputsHashBase + 138#64, v, h1⟩
        (Reached (if stop = a + 40#64 then coreRV64OutputsHashBase + 166#64
            else coreRV64OutputsHashBase + 116#64) fun q out =>
          Buffered out (sp + 16#64) (pre ++ message x) ∧
            Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 40#64 ∧
            Keeps loopKept q u) := by
    intro v v11 v2 v8 v9 v18 v19 kept
    refine (roundScript (a := a) (stop := stop) (pre := pre ++ Codec.encode x.value) cover keep
      codes hasher stack row' prior
      (by rw [List.length_append, width]; omega) v2 v8 v9 v18 v19 v11).mono fun t h => ?_
    obtain ⟨at_, hashed, changes', frozen', q8, kept'⟩ := h
    refine ⟨at_, ?_, changes.trans changes', frozen.trans frozen', q8,
      fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [message]
    simpa only [List.append_assoc] using hashed
  have half : (word x.scriptPubKey.code.val.length).setWidth 32 =
      BitVec.ofNat 32 x.scriptPubKey.code.val.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have back (y : BitVec 32) : (y.signExtend 64).setWidth 32 = y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show i < 64 by omega, ↓reduceIte]
  have code' := codes .outputsHash
  unfold Storage at stored
  rw [show a + 8#64 + 28 = a + 36#64 by rw [BitVec.add_assoc]; rfl] at stored
  rcases stored with ⟨size, inline, -⟩ | ⟨size, -⟩
  · have size1 : readLE h1 (a + 36#64) 4 = BitVec.ofNat 64 x.scriptPubKey.code.val.length :=
      field.trans size
    rv_run code' 98 108 116 138 166
    rw [half, (size_field short).1]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [toNat_small (by omega)] at no
      exact absurd inline no
    exact rest (by simp only [↓readPut]; exact half) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_keeps)
  · have size1 : readLE h1 (a + 36#64) 4 =
        BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29) := field.trans size
    have more29 : (word (x.scriptPubKey.code.val.length + 29)).setWidth 32 =
        BitVec.ofNat 32 (x.scriptPubKey.code.val.length + 29) := by
      apply BitVec.eq_of_toNat_eq
      simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rv_run code' 98 108 116 138 166
    rw [more29]
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr (size_field short).2.1))
      fun _ => ?_
    have less (y : Word) :
        (y + 18446744073709551587#64).setWidth 32 = y.setWidth 32 - 29#32 := by
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.sub_eq_add_neg]
      exact congrArg (y.setWidth 32 + ·) (by decide)
    rv_run code' 98 108 116 138 166
    exact rest (by
      simp only [↓readPut, back, less]
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)

/-- The room that the messages of the outputs take. -/
private def weight (l : List TxOut) : Nat :=
  (l.map fun x => 17 + x.scriptPubKey.code.val.length).sum

private theorem message_length (x : TxOut) :
    (message x).length ≤ 17 + x.scriptPubKey.code.val.length := by
  have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
  have prefix_ := CompactSize.encode_length_le
    (UInt64.ofNat x.scriptPubKey.code.val.length)
  simp only [message, List.length_append, width]
  omega

private theorem outputsLoop (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (codes : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (rows : Rows p (OutputAt p) 40 a (x :: xs) heap)
    (room : a.toNat + 40 * (x :: xs).length < 2 ^ 63) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + weight (x :: xs) < 2 ^ 64) (u2 : u 2 = sp) (u8 : u 8 = a)
    (u9 : u 9 = sp + 16#64) (u18 : u 18 = 28#64)
    (u19 : u 19 = a + BitVec.ofNat 64 (40 * (x :: xs).length)) (u20 : u 20 = sp + 8#64) :
    Leads p lib ⟨coreRV64OutputsHashBase + 116#64, u, heap⟩
      (Reached (coreRV64OutputsHashBase + 166#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ (x :: xs).flatMap message) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ Keeps loopKept q u) := by
  induction xs generalizing x a pre u heap with
  | nil =>
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at small
    refine (outputsStep (stop := a + 40#64) cover keep codes hasher stack rows.1 prior
      (by omega) u2 u8 u9 u18 u19 u20).mono fun t h => ?_
    obtain ⟨at_, hashed, changes, frozen, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, by simpa using hashed, changes, frozen, keeps⟩
  | cons y ys ih =>
    have length : (x :: y :: ys).length = ys.length + 2 := rfl
    have split : weight (x :: y :: ys) =
        17 + x.scriptPubKey.code.val.length + weight (y :: ys) := by
      simp only [weight, List.map_cons, List.sum_cons]
    refine (outputsStep cover keep codes hasher stack rows.1 prior (by omega)
      u2 u8 u9 u18 u19 u20).bind ?_
    rintro ⟨_, q, h⟩ ⟨at_, hashed, changes, frozen, q8, keeps⟩
    dsimp only at at_ hashed changes frozen q8 keeps
    rw [ite_eq_right fun eq => more_rows (by decide) (length ▸ room) (length ▸ eq)] at at_
    subst at_
    refine (ih (x := y) (a := a + 40#64) (u := q) (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (rows := rows.2.frozen frozen) (room := next_room room)
      (prior := hashed) (small := ?_) (u2 := ?_) (u8 := q8) (u9 := ?_) (u18 := ?_)
      (u19 := ?_) (u20 := ?_)).mono fun t h => ?_
    · have := message_length x
      simp only [List.length_append]
      omega
    · rw [keeps 2 (by decide), u2]
    · rw [keeps 9 (by decide), u9]
    · rw [keeps 18 (by decide), u18]
    · rw [keeps 19 (by decide), u19, BitVec.add_assoc]
      exact next_rows
    · rw [keeps 20 (by decide), u20]
    · obtain ⟨at_, hashed, changes', frozen', keeps'⟩ := h
      refine ⟨at_, ?_, changes.trans changes', frozen.trans frozen', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

private theorem short_scripts : ∀ {a : Word} {l : List TxOut},
    Rows p (OutputAt p) 40 a l m → weight l ≤ l.length * (17 + 2 ^ 31)
  | _, [], _ => Nat.zero_le _
  | a, x :: l, rows => by
    have head := rows.1.script.small
    have tail := short_scripts rows.2
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at tail ⊢
    omega

set_option maxRecDepth 65536 in
/-- `GetOutputsSHA256` stores the SHA-256 of the outputs of the transaction at A1
at A0. -/
theorem leads_outputsHash (host : Host p lib cell m) (codes : Linked p CoreInitRV64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (vector : VectorAt p (OutputAt p) 40 (r 11 + 24#64) xs m) (count : xs.length < 2 ^ 31)
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4288#64, 4288) (r 10, 32)) :
    Leads p lib ⟨coreRV64OutputsHashBase, r, m⟩
      (Returned ⟨coreRV64OutputsHashBase, r, m⟩ [(r 10, 32), (r 2 - 4288#64, 4288)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) (Sha256.sha256 (encodeElems xs)) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  obtain ⟨⟨shown, fixed⟩, b, first, last, room, rows⟩ := vector
  have end_ : readLE m (r 11 + 32#64) 8 = b + BitVec.ofNat 64 (40 * xs.length) := by
    rw [show r 11 + 32#64 = r 11 + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact last
  have total : weight xs < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (short_scripts rows) ?_
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right count (by decide)) (by decide)
  have code' := codes .outputsHash
  rv_run code' 98 108 116 138 166
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q h1 changes1 prior
  have code' := codes .outputsHash
  rv_run code' 98 108 116 138 166
  refine (?rounds : Leads p lib _ (Reached (coreRV64OutputsHashBase + 166#64) fun u out =>
    Buffered out (r 2 - 176#64) (xs.flatMap message) ∧
      Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
      u 2 = r 2 - 192#64 ∧ u 9 = r 2 - 176#64 ∧ u 21 = r 10 ∧ u 22 = cell ∧
      Keeps idle u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil]
        exact prior
      all_goals rv_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := some_rows (step := 40) (n := xs.length) (by decide) room
        exact (far yes).elim
      have rounds : ∀ u : Nat → Word, u 2 = r 2 - 192#64 → u 8 = b →
          u 9 = r 2 - 192#64 + 16#64 → u 18 = 28#64 →
          u 19 = b + BitVec.ofNat 64 (40 * (x :: xs).length) → u 20 = r 2 - 192#64 + 8#64 →
          u 21 = r 10 → u 22 = cell → Keeps idle u r →
          Leads p lib ⟨coreRV64OutputsHashBase + 116#64, u, h1⟩
            (Reached (coreRV64OutputsHashBase + 166#64) fun w out =>
              Buffered out (r 2 - 176#64) ((x :: xs).flatMap message) ∧
                Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
                w 2 = r 2 - 192#64 ∧ w 9 = r 2 - 176#64 ∧ w 21 = r 10 ∧ w 22 = cell ∧
                Keeps idle w r) := by
        intro u u2 u8 u9 u18 u19 u20 u21 u22 kept
        have start : Buffered h1 (r 2 - 192#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
          exact prior
        have room192 : Owned p.readable p.writable 16 (r 2 - 192#64 - 4096#64, 4288) := by region
        refine (outputsLoop cover keep codes hasher room192 rows room start
          (by simp only [List.length_nil]; omega) u2 u8 u9 u18 u19 u20).mono fun t h => ?_
        obtain ⟨at_, hashed, changes, frozen, keeps⟩ := h
        refine ⟨at_, ?_, changes, frozen, (keeps 2 (by decide)).trans u2, ?_,
          (keeps 21 (by decide)).trans u21, (keeps 22 (by decide)).trans u22, fun j mem =>
          (keeps j ((show idle ⊆ loopKept by decide) mem)).trans (kept j mem)⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at hashed
          simpa only [subLiteral] using hashed
        · rw [keeps 9 (by decide), u9]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
      rv_run code' 98 108 116 138 166
      refine rounds _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  case finish =>
    rintro ⟨_, u, out⟩ ⟨at_, hashed, changes, frozen, u2, u9, u21, u22, kept⟩
    dsimp only at at_ hashed changes frozen u2 u9 u21 u22 kept
    subst at_
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .outputsHash
    rv_run code' 98 108 116 138 166
    rv_call leads_clear fns (n := 32) (be := 8) with q h2 changes2 zeros
    have hashed := buffered_across hashed changes2 (by region)
    have code' := codes .outputsHash
    rv_run code' 98 108 116 138 166
    rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
      (prior := by simp only [subLiteral] at hashed ⊢; exact hashed)
      with q h3 changes3 digest
    have code' := codes .outputsHash
    rv_run code' 98 108 116 138 166
    rv_run code' 98 108 116 138 166
    rv_return
    refine ⟨by rv_fact, ?_⟩
    rw [encode_outputs]
    exact digest

end BtcLean.Impl.ISA.RV64.Chain
