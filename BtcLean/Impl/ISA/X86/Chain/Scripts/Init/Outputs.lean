import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # The hash over the outputs in Core on x86-64

  `GetOutputsSHA256` hashes the amount and the script of every output.

  Checked claims:
  * `leads_outputsHash`: the function stores the SHA-256 of all outputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Given OutputAt ScriptAt VectorAt Rows Spells buffered_across
  spells_across spells_value changes_frozen some_rows more_rows next_room next_rows signed_size)
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {fs a sp data : Word} {m m0 heap : Memory}
  {r u : Nat → Word} {f g : Flags} {pre code : List UInt8} {x : TxOut} {xs : List TxOut}
  {stop : Word}

/-- The stack of the loop: the called functions, the word for the amount and the
hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4104#64, 4104), (sp + 8#64, 8), (sp + 16#64, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [3, 4, 5, 12, 13, 15]

private theorem roundFrozen (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (changes : Changes (roundRanges sp) m heap) : Frozen (user p) m heap := by
  refine changes_frozen (p := user p) changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp - 4104#64, 4104))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 8#64, 8))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 16#64, 104))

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

/-- The low half of a register, extended with zeros. -/
private theorem extended {v : Word} {n : Nat} (h : v.setWidth 32 = BitVec.ofNat 32 n)
    (small : n < 2 ^ 32) : (v.setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The number of bytes that the code takes from the size field `v` of a
script. -/
private theorem picked {v : Word} {n : Nat} (small : n < 2 ^ 31)
    (h : v = BitVec.ofNat 64 n ∧ n ≤ 28 ∨ v = BitVec.ofNat 64 (n + 29)) :
    (if 28 < (v.setWidth 32).toNat then
        ((v + 18446744073709551587#64).setWidth 32).setWidth 64 else v) =
      BitVec.ofNat 64 n := by
  have half {k : Nat} (lt : k < 2 ^ 32) : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k :=
    BitVec.setWidth_ofNat_of_le (by decide) k
  have count {k : Nat} (lt : k < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have less (y : Word) :
      (y + 18446744073709551587#64).setWidth 32 = y.setWidth 32 - 29#32 := by
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.sub_eq_add_neg]
    exact congrArg (y.setWidth 32 + ·) (by decide)
  rcases h with ⟨rfl, short⟩ | rfl
  · rw [half (by omega), count (by omega), ite_eq_right (Nat.not_lt.mpr short)]
  · rw [less, half (by omega), count (by omega), ite_eq_left (by omega), BitVec.ofNat_add,
      BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, count (by omega), BitVec.toNat_ofNat]

/-- Where a round goes on. -/
private abbrev after (stop a : Word) : Word :=
  if stop = a + 40#64 then coreAMD64OutputsHashBase + 176#64
    else coreAMD64OutputsHashBase + 107#64

/-- What a round leaves. -/
private abbrev Rounded (p : Permissions) (sp a : Word) (message : List UInt8) (u : Nat → Word)
    (heap : Memory) (q : Nat → Word) (out : Memory) : Prop :=
  Buffered out (sp + 16#64) message ∧ Changes (roundRanges sp) heap out ∧
    Frozen (user p) heap out ∧ Forward q ∧ q 14 = a + 40#64 ∧ Keeps loopKept q u

/-- The end of a round: the next record. -/
private theorem roundEnd (code : Linked p CoreInitAMD64.image heap) (df : Forward u)
    (u14 : u 14 = a) (u5 : u 5 = stop) :
    Leads p lib ⟨coreAMD64OutputsHashBase + 98#64, u, g, heap, fs⟩
      (Reached (after stop a) fs fun q out =>
        out = heap ∧ Forward q ∧ q 14 = a + 40#64 ∧ Keeps loopKept q u) := by
  have code' := code .outputsHash
  x_run code' 80 88 107 176
  refine .done ⟨by unfold after; split <;> rfl, rfl, rfl, by x_fact, by x_fact, ?_⟩
  clear u14 u5
  x_keeps

set_option maxRecDepth 65536 in
/-- The script bytes go to the hasher. The length of the script is in EDX. -/
private theorem roundWrite (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (prior : Buffered heap (sp + 16#64) pre) (text : Spells data code heap)
    (src : Shown (reads p) 1 (data, code.length))
    (one : Apart (sp - 4104#64, 4104) (data, code.length))
    (two : Apart (sp + 16#64, 104) (data, code.length))
    (small : pre.length + code.length < 2 ^ 64) (short : code.length < 2 ^ 31) (df : Forward u)
    (u4 : u 4 = sp) (u14 : u 14 = a) (u3 : u 3 = sp + 16#64) (u5 : u 5 = stop)
    (u6 : u 6 = data) (u2 : (u 2).setWidth 32 = BitVec.ofNat 32 code.length) :
    Leads p lib ⟨coreAMD64OutputsHashBase + 88#64, u, g, heap, fs⟩
      (Reached (after stop a) fs (Rounded p sp a (pre ++ code) u heap)) := by
  have code' := codes .outputsHash
  x_run code' 98 107 176
  rw [extended u2 (by omega)]
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 1)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp - 8#64, 8)]) (by region) (by region))
    (text := by
      simp only [↓readPut]
      exact spells_across text (rs := [(sp - 8#64, 8)]) (by region) rfl (by region))
    (length := rfl) (small := small) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  have frozen' := roundFrozen stack changes
  refine (roundEnd (a := a) (stop := stop) codes (by x_fact) (by x_fact)
    (by x_fact)).mono fun t h => ?_
  obtain ⟨at_, tls, same, forward, q14, keeps⟩ := h
  refine ⟨at_, tls, ?_⟩
  rw [same]
  refine ⟨prior, changes, frozen', forward, q14, fun j mem => (keeps j mem).trans ?_⟩
  have : Keeps loopKept q u := by clear u14 u3 u5 u6 u2; x_keeps
  exact this j mem

set_option maxRecDepth 65536 in
/-- One round: the amount, the length of the script and the script go to the
hasher. -/
private theorem outputsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232)) (row : OutputAt (user p) a x heap)
    (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 17 + x.scriptPubKey.code.val.length < 2 ^ 64) (df : Forward u)
    (u4 : u 4 = sp) (u14 : u 14 = a) (u3 : u 3 = sp + 16#64) (u5 : u 5 = stop)
    (u12 : u 12 = sp + 8#64) :
    Leads p lib ⟨coreAMD64OutputsHashBase + 107#64, u, g, heap, fs⟩
      (Reached (after stop a) fs (Rounded p sp a (pre ++ message x) u heap)) := by
  have row' := row
  obtain ⟨⟨shown', fixed'⟩, value, script⟩ := row
  have shown : Shown (reads p) 8 (a, 40) := shown'
  have fixed : Fixed (writes p) (a, 40) := fixed'
  have short := script.small
  obtain ⟨data, stored, ⟨⟨textShown', textFixed⟩, _, text'⟩⟩ := script.stored
  have textShown : Shown (reads p) 1 (data, x.scriptPubKey.code.val.length) := textShown'
  have textFixed' : Fixed (writes p) (data, x.scriptPubKey.code.val.length) := textFixed
  have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
  have code' := codes .outputsHash
  x_run code' 80 88 98 176
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 8#64, 8), (sp - 8#64, 8)]) (by region)
        (by region))
    (text := spells_value (x := x.value) (by x_fact)) (length := width) (small := by omega)
    with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have changes : Changes (roundRanges sp) heap h1 := by region
  have frozen := roundFrozen stack changes
  have field : readLE h1 (a + 36#64) 4 = readLE heap (a + 36#64) 4 :=
    (Given.mk shown' fixed' : Given (user p) 8 (a, 40)).field frozen 36 4 (by decide)
  have code' := codes .outputsHash
  x_run code' 80 88 98 176
  have prefix_ : (CompactSize.encode
      (UInt64.ofNat x.scriptPubKey.code.val.length)).length ≤ 9 :=
    CompactSize.encode_length_le _
  unfold Storage at stored
  rw [show a + 8#64 + 28 = a + 36#64 by rw [BitVec.add_assoc]; rfl] at stored
  have sized : readLE heap (a + 36#64) 4 = BitVec.ofNat 64 x.scriptPubKey.code.val.length ∧
      x.scriptPubKey.code.val.length ≤ 28 ∨
      readLE heap (a + 36#64) 4 = BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29) := by
    rcases stored with ⟨size, inline, -⟩ | ⟨size, -⟩
    exacts [.inl ⟨size, inline⟩, .inr size]
  x_call leads_hasherCount cover hasher (site := by constructor <;> x_side)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp - 8#64, 8)]) (by region) (by region))
    (n := x.scriptPubKey.code.val.length)
    (size := by simp only [↓readPut]; exact picked short sized)
    (small := by simp only [List.length_append, width]; omega) with q h2 changes2 prior
  have changes2 : Changes (roundRanges sp) heap h2 := by region
  have frozen2 := roundFrozen stack changes2
  have field2 : readLE h2 (a + 36#64) 4 = readLE heap (a + 36#64) 4 :=
    (Given.mk shown' fixed' : Given (user p) 8 (a, 40)).field frozen2 36 4 (by decide)
  have ptr2 : readLE h2 (a + 8#64) 8 = readLE heap (a + 8#64) 8 :=
    (Given.mk shown' fixed' : Given (user p) 8 (a, 40)).field frozen2 8 8 (by decide)
  have code' := codes .outputsHash
  x_run code' 80 88 98 176
  have text : Spells data x.scriptPubKey.code.val h2 := fun i lt =>
    (frozen2 _ (textFixed _ (hits_offset lt))).trans (text' i lt)
  have half : (BitVec.ofNat 64 x.scriptPubKey.code.val.length).setWidth 32 =
      BitVec.ofNat 32 x.scriptPubKey.code.val.length :=
    BitVec.setWidth_ofNat_of_le (by decide) _
  have keeps : Keeps loopKept q u := by clear u14 u3 u5 u12; x_keeps
  have zeroLength : BitVec.ofNat 32 x.scriptPubKey.code.val.length = 0#32 →
      x.scriptPubKey.code.val = [] := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  have total : (pre ++ Codec.encode x.value ++ CompactSize.encode
      (UInt64.ofNat x.scriptPubKey.code.val.length)).length +
      x.scriptPubKey.code.val.length < 2 ^ 64 := by
    simp only [List.length_append, width]
    omega
  have one : Apart (sp - 4104#64, 4104) (data, x.scriptPubKey.code.val.length) := by region
  have two : Apart (sp + 16#64, 104) (data, x.scriptPubKey.code.val.length) := by region
  have q4 : q 4 = sp := by x_fact
  have q3 : q 3 = sp + 16#64 := by x_fact
  have q5 : q 5 = stop := by x_fact
  have q14 : q 14 = a := by x_fact
  have joined : message x = Codec.encode x.value ++
      CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
        x.scriptPubKey.code.val := rfl
  have skip : x.scriptPubKey.code.val = [] → ∀ {v : Nat → Word} {g' : Flags}, Forward v →
      v 14 = a → v 5 = stop → Keeps loopKept v u →
      Leads p lib ⟨coreAMD64OutputsHashBase + 98#64, v, g', h2, fs⟩
        (Reached (after stop a) fs (Rounded p sp a (pre ++ message x) u heap)) := by
    intro none v g' forward v14 v5 kept
    refine (roundEnd (a := a) (stop := stop) codes forward v14 v5).mono fun t h => ?_
    obtain ⟨at_, tls, same, forward', q14', kept'⟩ := h
    refine ⟨at_, tls, ?_⟩
    rw [same]
    refine ⟨?_, changes2, frozen2, forward', q14', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [joined]
    simp only [none, List.append_nil, List.length_nil, ← List.append_assoc] at prior ⊢
    exact prior
  have send : ∀ {v : Nat → Word} {g' : Flags}, Forward v → v 4 = sp → v 14 = a →
      v 3 = sp + 16#64 → v 5 = stop → v 6 = data →
      (v 2).setWidth 32 = BitVec.ofNat 32 x.scriptPubKey.code.val.length →
      Keeps loopKept v u →
      Leads p lib ⟨coreAMD64OutputsHashBase + 88#64, v, g', h2, fs⟩
        (Reached (after stop a) fs (Rounded p sp a (pre ++ message x) u heap)) := by
    intro v g' forward v4 v14 v3 v5 v6 v2 kept
    refine (roundWrite (a := a) (stop := stop) (data := data) cover keep codes hasher stack
      prior text textShown one two total short forward v4 v14 v3 v5 v6 v2).mono fun t h => ?_
    obtain ⟨at_, tls, message', changes', frozen', forward', q14', kept'⟩ := h
    refine ⟨at_, tls, ?_, changes2.trans changes', frozen2.trans frozen', forward', q14',
      fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [joined]
    simpa only [List.append_assoc] using message'
  rcases stored with ⟨size, inline, at_⟩ | ⟨size, at_⟩
  · have size1 : readLE h2 (a + 36#64) 4 = BitVec.ofNat 64 x.scriptPubKey.code.val.length :=
      field2.trans size
    have held : readLE heap (a + 36#64) 4 = BitVec.ofNat 64 x.scriptPubKey.code.val.length :=
      size
    rw [held, half]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at no
      exact absurd inline no
    have code' := codes .outputsHash
    x_run code' 88 98 176
    rw [half]
    refine leads_branch (fun zero => ?_) fun more => ?_
    · exact skip (zeroLength zero) (by x_fact) (by x_fact) (by x_fact)
        (by clear u14 u3 u5 u12; x_keeps)
    · have code' := codes .outputsHash
      x_run code' 88 98 176
      refine send ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, at_, half,
        by clear u14 u3 u5 u12; x_keeps]
  · have size1 : readLE h2 (a + 36#64) 4 =
        BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29) := field2.trans size
    have held : readLE heap (a + 36#64) 4 =
        BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29) := size
    have ptr : readLE h2 (a + 8#64) 8 = data := ptr2.trans at_
    have more29 : (BitVec.ofNat 64 (x.scriptPubKey.code.val.length + 29)).setWidth 32 =
        BitVec.ofNat 32 (x.scriptPubKey.code.val.length + 29) :=
      BitVec.setWidth_ofNat_of_le (by decide) _
    rw [held, more29]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at yes
      exact absurd yes (by omega)
    have code' := codes .outputsHash
    x_run code' 88 98 176
    rw [more29, BitVec.ofNat_add, BitVec.add_sub_cancel]
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none := congrArg (· - 29#32) zero
      simp only [BitVec.add_sub_cancel, BitVec.sub_self] at none
      exact skip (zeroLength none) (by x_fact) (by x_fact) (by x_fact)
        (by clear u14 u3 u5 u12; x_keeps)
    have code' := codes .outputsHash
    x_run code' 88 98 176
    have back (y : BitVec 32) : (y.setWidth 64).setWidth 32 = y := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    refine send ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    exacts [by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, back _,
      by clear u14 u3 u5 u12; x_keeps]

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
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (rows : Rows (user p) (OutputAt (user p)) 40 a (x :: xs) heap)
    (room : a.toNat + 40 * (x :: xs).length < 2 ^ 63) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + weight (x :: xs) < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp)
    (u14 : u 14 = a) (u3 : u 3 = sp + 16#64)
    (u5 : u 5 = a + BitVec.ofNat 64 (40 * (x :: xs).length)) (u12 : u 12 = sp + 8#64) :
    Leads p lib ⟨coreAMD64OutputsHashBase + 107#64, u, g, heap, fs⟩
      (Reached (coreAMD64OutputsHashBase + 176#64) fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ (x :: xs).flatMap message) ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          Keeps loopKept q u) := by
  induction xs generalizing x a pre u g heap with
  | nil =>
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at small
    refine (outputsStep (stop := a + 40#64) cover keep codes hasher stack rows.1 prior
      (by omega) df u4 u14 u3 u5 u12).mono fun t h => ?_
    obtain ⟨at_, tls, hashed, changes, frozen, forward, -, keeps⟩ := h
    unfold after at at_
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, tls, by simpa using hashed, changes, frozen, forward, keeps⟩
  | cons y ys ih =>
    have length : (x :: y :: ys).length = ys.length + 2 := rfl
    have split : weight (x :: y :: ys) =
        17 + x.scriptPubKey.code.val.length + weight (y :: ys) := by
      simp only [weight, List.map_cons, List.sum_cons]
    refine (outputsStep cover keep codes hasher stack rows.1 prior (by omega)
      df u4 u14 u3 u5 u12).bind ?_
    rintro ⟨_, q, g', heap', _⟩ ⟨at_, tls, hashed, changes, frozen, forward, q14, keeps⟩
    dsimp only at at_ tls hashed changes frozen forward q14 keeps
    unfold after at at_
    rw [ite_eq_right fun eq => more_rows (by decide) (length ▸ room) (length ▸ eq)] at at_
    subst at_
    subst tls
    refine (ih (x := y) (a := a + 40#64) (u := q) (g := g') (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (rows := rows.2.frozen frozen) (room := next_room room)
      (prior := hashed) (small := ?_) (df := forward) (u4 := ?_) (u14 := q14) (u3 := ?_)
      (u5 := ?_) (u12 := ?_)).mono fun t h => ?_
    · have := message_length x
      simp only [List.length_append]
      omega
    · rw [keeps 4 (by decide), u4]
    · rw [keeps 3 (by decide), u3]
    · rw [keeps 5 (by decide), u5, BitVec.add_assoc]
      exact next_rows
    · rw [keeps 12 (by decide), u12]
    · obtain ⟨at_, tls, hashed, changes', frozen', forward', keeps'⟩ := h
      refine ⟨at_, tls, ?_, changes.trans changes', frozen.trans frozen', forward', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

private theorem short_scripts : ∀ {a : Word} {l : List TxOut},
    Rows (user p) (OutputAt (user p)) 40 a l m → weight l ≤ l.length * (17 + 2 ^ 31)
  | _, [], _ => Nat.zero_le _
  | a, x :: l, rows => by
    have head := rows.1.script.small
    have tail := short_scripts rows.2
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at tail ⊢
    omega

set_option maxRecDepth 65536 in
/-- `GetOutputsSHA256` stores the SHA-256 of the outputs of the transaction at RSI
at RDI. -/
theorem leads_outputsHash (host : Host p lib fs) (codes : Linked p CoreInitAMD64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
    (top : Shown (reads p) 8 (r 4, 8))
    (vector : VectorAt (user p) (OutputAt (user p)) 40 (r 6 + 24#64) xs m)
    (count : xs.length < 2 ^ 31) (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4280#64, 4288) (r 7, 32)) :
    Leads p lib ⟨coreAMD64OutputsHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64OutputsHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4280#64, 4280)] fun q heap => q 0 = r 7 ∧
          Spells (r 7) (Sha256.sha256 (encodeElems xs)) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain ⟨⟨shown', fixed'⟩, b, first, last, room, rows⟩ := vector
  have shown : Shown (reads p) 8 (r 6 + 24#64, 24) := shown'
  have fixed : Fixed (writes p) (r 6 + 24#64, 24) := fixed'
  have total : weight xs < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (short_scripts rows) ?_
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right count (by decide)) (by decide)
  have code' := codes .outputsHash
  x_run code' 107 176
  x_clear heap changes zeros
  have code' := codes .outputsHash
  x_run code' 107 176
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q h1 changes1 prior
  have all : Changes [(r 4 - 4280#64, 4280)] m h1 := by region
  have same : Frozen (user p) m h1 :=
    changes_frozen (p := user p) all (by simpa using stack.write)
  have header : Given (user p) 8 (r 6 + 24#64, 24) := ⟨shown', fixed'⟩
  have first' : readLE h1 (r 6 + 24#64) 8 = b := by
    have := header.field same 0 8 (by decide)
    simp only [BitVec.add_zero] at this
    exact this.trans first
  have last' : readLE h1 (r 6 + 32#64) 8 = b + BitVec.ofNat 64 (40 * xs.length) := by
    have := (header.field same 8 8 (by decide)).trans last
    have shift : r 6 + 24#64 + 8#64 = r 6 + 32#64 := by rw [BitVec.add_assoc]; rfl
    rwa [← shift]
  have code' := codes .outputsHash
  x_run code' 107 176
  refine (?rounds : Leads p lib _ (Reached (coreAMD64OutputsHashBase + 176#64) fs fun u out =>
    Buffered out (r 4 - 152#64) (xs.flatMap message) ∧
      Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧ Forward u ∧
      u 4 = r 4 - 168#64 ∧ u 3 = r 4 - 152#64 ∧ u 13 = r 7 ∧ Keeps [15] u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil] at prior ⊢
        exact prior
      all_goals x_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · exact absurd yes (some_rows (step := 40) (n := xs.length) (by decide) room)
      have rounds : ∀ (u : Nat → Word) (g : Flags), Forward u → u 4 = r 4 - 168#64 →
          u 14 = b → u 3 = r 4 - 168#64 + 16#64 →
          u 5 = b + BitVec.ofNat 64 (40 * (x :: xs).length) → u 12 = r 4 - 168#64 + 8#64 →
          u 13 = r 7 → Keeps [15] u r →
          Leads p lib ⟨coreAMD64OutputsHashBase + 107#64, u, g, h1, fs⟩
            (Reached (coreAMD64OutputsHashBase + 176#64) fs fun w out =>
              Buffered out (r 4 - 152#64) ((x :: xs).flatMap message) ∧
                Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧
                Forward w ∧ w 4 = r 4 - 168#64 ∧ w 3 = r 4 - 152#64 ∧ w 13 = r 7 ∧
                Keeps [15] w r) := by
        intro u g forward u4 u14 u3 u5 u12 u13 kept
        have start : Buffered h1 (r 4 - 168#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc] at prior ⊢
          exact prior
        have room168 : Owned (reads p) (writes p) 16 (r 4 - 168#64 - 4112#64, 4232) := by region
        refine (outputsLoop cover keep codes hasher room168 rows room start
          (by simp only [List.length_nil]; omega) forward u4 u14 u3 u5 u12).mono fun t h => ?_
        obtain ⟨at_, tls, hashed, changes, frozen, forward', keeps⟩ := h
        refine ⟨at_, tls, ?_, changes, frozen, forward', (keeps 4 (by decide)).trans u4, ?_,
          (keeps 13 (by decide)).trans u13, fun j mem => ?_⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at hashed ⊢
          exact hashed
        · rw [keeps 3 (by decide), u3]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
        · obtain rfl := List.mem_singleton.mp mem
          exact (keeps 15 (by decide)).trans (kept 15 (by decide))
      have code' := codes .outputsHash
      x_run code' 107 176
      refine rounds _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> x_fact
  case finish =>
    rintro ⟨_, u, g, out, _⟩ ⟨at_, tls, hashed, changes, frozen, forward, u4, u3, u13, kept⟩
    dsimp only at at_ tls hashed changes frozen forward u4 u3 u13 kept
    subst at_
    subst tls
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .outputsHash
    x_run code' 107 176
    x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
      (prior := by
        simp only [↓readPut, subLiteral] at hashed ⊢
        exact buffered_across hashed (rs := [(r 7, 32), (r 4 - 176#64, 8)]) (by region)
          (by region))
      with q h3 changes3 digest
    have code' := codes .outputsHash
    x_run code' 107 176
    x_run code' 107 176
    x_return
    refine ⟨by x_fact, ?_⟩
    rw [encode_outputs]
    exact digest

end BtcLean.Impl.ISA.X86.Chain
