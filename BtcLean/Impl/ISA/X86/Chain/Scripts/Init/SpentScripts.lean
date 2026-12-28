import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Words
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # The hash over the spent scripts in Core on x86-64

  `GetSpentScriptsSHA256` hashes every script of a vector of outputs with its
  compact size. The vector and the blocks of the scripts are in writable memory.

  Checked claims:
  * `leads_spentScriptsHash`: the function stores the SHA-256 of all scripts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt outputRanges Spells buffered_across spells_across
  changes_frozen next_rows offsets_apart owned_slice part_slice scriptBlock)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a b sp stop : Word}
  {m heap : Memory} {r u : Nat → Word} {f g : Flags} {pre : List UInt8}
  {out : List UInt8 × Word} {outs rest : List (List UInt8 × Word)} {scripts : List Script}

/-- The stack of the loop: the called functions and the hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4104#64, 4104), (sp, 104)]

/-- The registers that the loop keeps. -/
private abbrev loopKept : List Nat := [4, 5, 12, 13, 15]

/-- The record at `a` with a script, apart from the stack of the loop. -/
private structure Record (p : Permissions) (sp a : Word) (out : List UInt8 × Word)
    (m : Memory) : Prop where
  object : Owned (reads p) (writes p) 8 (a + 8#64, 32)
  size : readLE m (a + 36#64) 4 =
    BitVec.ofNat 64 (if out.1.length ≤ 28 then out.1.length else out.1.length + 29)
  place : (out.1.length ≤ 28 ∧ out.2 = a + 8#64) ∨ 28 < out.1.length ∧
    readLE m (a + 8#64) 8 = out.2 ∧ Owned (reads p) (writes p) 1 (out.2, out.1.length)
  small : out.1.length + 29 < 2 ^ 32
  text : Spells out.2 out.1 m
  objectGap : Apart (sp - 4112#64, 4264) (a + 8#64, 32)
  dataGap : 28 < out.1.length → Apart (sp - 4112#64, 4264) (out.2, out.1.length)

private theorem roundPart : ∀ g ∈ roundRanges sp, Part g (sp - 4112#64, 4264) := by
  intro g mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> region

private theorem Record.textGap (h : Record p sp a out m) :
    Apart (sp - 4112#64, 4264) (out.2, out.1.length) := by
  rcases h.place with ⟨short, at_⟩ | ⟨long, -, -⟩
  · rw [at_]
    refine h.objectGap.mono_right ?_
    have part := part_slice (a := a + 8#64) (o := 0) (k := out.1.length) (n := 32) (by omega)
    rwa [BitVec.add_zero] at part
  · exact h.dataGap long

private theorem Record.across {rs : List (Word × Nat)} (h : Record p sp a out m)
    (changes : Changes rs m heap) (inside : ∀ g ∈ rs, Part g (sp - 4112#64, 4264)) :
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

private theorem roundFrozen (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4216))
    (changes : Changes (roundRanges sp) m heap) : Frozen (user p) m heap := by
  refine changes_frozen (p := user p) changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp - 4104#64, 4104))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp, 104))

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

/-- The number of bytes that the code takes from the size field `v` of a
script. -/
private theorem picked {v : Word} {n : Nat} (small : n + 29 < 2 ^ 32)
    (h : v = BitVec.ofNat 64 n ∧ n ≤ 28 ∨ v = BitVec.ofNat 64 (n + 29) ∧ 28 < n) :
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
  rcases h with ⟨rfl, short⟩ | ⟨rfl, long⟩
  · rw [half (by omega), count (by omega), ite_eq_right (Nat.not_lt.mpr short)]
  · rw [less, half (by omega), count (by omega), ite_eq_left (by omega), BitVec.ofNat_add,
      BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, count (by omega), BitVec.toNat_ofNat]

/-- The low half of a register, extended with zeros. -/
private theorem extended {v : Word} {n : Nat} (h : v.setWidth 32 = BitVec.ofNat 32 n)
    (small : n < 2 ^ 32) : (v.setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Where a round goes on. -/
private abbrev after (stop a : Word) : Word :=
  if stop = a + 40#64 then coreAMD64ScriptsHashBase + 160#64
    else coreAMD64ScriptsHashBase + 113#64

/-- What a round leaves. -/
private abbrev Rounded (p : Permissions) (sp stop a : Word) (message : List UInt8)
    (u : Nat → Word) (heap : Memory) (q : Nat → Word) (out : Memory) : Prop :=
  Buffered out sp message ∧ Changes (roundRanges sp) heap out ∧
    Frozen (user p) heap out ∧ Forward q ∧ (stop ≠ a + 40#64 → q 3 = a + 40#64 + 8#64) ∧
    Keeps loopKept q u

/-- The end of a round: the next record. -/
private theorem roundEnd (code : Linked p CoreInitAMD64.image heap) (df : Forward u)
    (u3 : u 3 = a + 8#64) (u12 : u 12 = stop) :
    Leads p lib ⟨coreAMD64ScriptsHashBase + 97#64, u, g, heap, fs⟩
      (Reached (after stop a) fs fun q out =>
        out = heap ∧ Forward q ∧ (stop ≠ a + 40#64 → q 3 = a + 40#64 + 8#64) ∧
          Keeps loopKept q u) := by
  have code' := code .scriptsHash
  x_run code' 80 84 113 160
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, rfl, rfl, by x_fact, fun ne => absurd yes ne, by clear u3 u12; x_keeps⟩
    unfold after
    rw [ite_eq_left yes]
    rfl
  have code' := code .scriptsHash
  x_run code' 80 84 113 160
  refine .done ⟨?_, rfl, rfl, by x_fact, fun _ => by x_fact, by clear u3 u12; x_keeps⟩
  unfold after
  rw [ite_eq_right no]
  rfl

set_option maxRecDepth 65536 in
/-- The script bytes go to the hasher. The length of the script is in EDX. -/
private theorem roundWrite (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4216))
    (prior : Buffered heap sp pre) {data : Word} {code : List UInt8} (text : Spells data code heap)
    (src : Shown (reads p) 1 (data, code.length))
    (gap : Apart (sp - 4112#64, 4216) (data, code.length))
    (small : pre.length + code.length < 2 ^ 64) (short : code.length < 2 ^ 32) (df : Forward u)
    (u4 : u 4 = sp) (u3 : u 3 = a + 8#64) (u5 : u 5 = sp) (u12 : u 12 = stop)
    (u14 : u 14 = data) (u2 : (u 2).setWidth 32 = BitVec.ofNat 32 code.length) :
    Leads p lib ⟨coreAMD64ScriptsHashBase + 84#64, u, g, heap, fs⟩
      (Reached (after stop a) fs (Rounded p sp stop a (pre ++ code) u heap)) := by
  have code' := codes .scriptsHash
  x_run code' 97 113 160
  rw [extended u2 short]
  have one : Apart (sp - 4104#64, 4104) (data, code.length) := by region
  have two : Apart (sp, 104) (data, code.length) := by region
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
  obtain ⟨at_, tls, same, forward, q3, keeps⟩ := h
  refine ⟨at_, tls, ?_⟩
  rw [same]
  refine ⟨prior, changes, frozen', forward, q3, fun j mem => (keeps j mem).trans ?_⟩
  have : Keeps loopKept q u := by clear u3 u12 u14 u2; x_keeps
  exact this j mem

set_option maxRecDepth 65536 in
/-- One round: the length of a script and the script go to the hasher. -/
private theorem scriptsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4216))
    (row : Record p sp a out heap) (prior : Buffered heap sp pre)
    (small : pre.length + 9 + out.1.length < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp)
    (u3 : u 3 = a + 8#64) (u5 : u 5 = sp) (u12 : u 12 = stop) :
    Leads p lib ⟨coreAMD64ScriptsHashBase + 113#64, u, g, heap, fs⟩
      (Reached (after stop a) fs (Rounded p sp stop a (pre ++ message out.1) u heap)) := by
  obtain ⟨object, size, place, short, text, objectGap, dataGap⟩ := row
  have shown : Shown (reads p) 8 (a + 8#64, 32) := ⟨object.aligned, object.read⟩
  have prefix_ : (CompactSize.encode (UInt64.ofNat out.1.length)).length ≤ 9 :=
    CompactSize.encode_length_le _
  generalize value : BitVec.ofNat 64 (if out.1.length ≤ 28 then out.1.length
    else out.1.length + 29) = w at size
  have sized : w = BitVec.ofNat 64 out.1.length ∧ out.1.length ≤ 28 ∨
      w = BitVec.ofNat 64 (out.1.length + 29) ∧ 28 < out.1.length := by
    rw [← value]
    split
    exacts [.inl ⟨rfl, ‹_›⟩, .inr ⟨rfl, by omega⟩]
  have narrowed : (w.setWidth 32).setWidth 64 = w := by
    rcases sized with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact extended (BitVec.setWidth_ofNat_of_le (by decide) _) (by omega)
  have code' := codes .scriptsHash
  x_run code' 80 84 97 160
  x_call leads_hasherCount cover hasher (site := by constructor <;> x_side)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp - 8#64, 8)]) (by region) (by region))
    (n := out.1.length)
    (size := by simp only [↓readPut, narrowed]; exact picked short sized)
    (small := by omega) with q h2 changes2 prior
  have changes2 : Changes (roundRanges sp) heap h2 := by region
  have frozen2 := roundFrozen stack changes2
  have field2 : readLE h2 (a + 36#64) 4 = readLE heap (a + 36#64) 4 := by
    refine changes2.read fun c mem => ?_
    rw [show a + 36#64 = a + 8#64 + BitVec.ofNat 64 28 by rw [BitVec.add_assoc]; rfl]
    exact ((objectGap.mono (roundPart _ mem)).mono_right (part_slice (by omega))).reads
  have ptr2 : readLE h2 (a + 8#64) 8 = readLE heap (a + 8#64) 8 := by
    refine changes2.read fun c mem => ?_
    have part := part_slice (a := a + 8#64) (o := 0) (k := 8) (n := 32) (by omega)
    rw [BitVec.add_zero] at part
    exact ((objectGap.mono (roundPart _ mem)).mono_right part).reads
  have textAt : Spells out.2 out.1 h2 :=
    spells_across text changes2 rfl fun _ mem => by
      rcases place with ⟨inline, at_⟩ | ⟨long, -, -⟩
      · have part := part_slice (a := a + 8#64) (o := 0) (k := out.1.length) (n := 32) (by omega)
        rw [BitVec.add_zero] at part
        rw [at_]
        exact ((objectGap.mono (roundPart _ mem)).mono_right part).reads
      · exact ((dataGap long).mono (roundPart _ mem)).reads
  have keeps : Keeps loopKept q u := by clear u3 u5 u12; x_keeps
  have total : (pre ++ CompactSize.encode (UInt64.ofNat out.1.length)).length +
      out.1.length < 2 ^ 64 := by
    rw [List.length_append]
    omega
  have half : (BitVec.ofNat 64 out.1.length).setWidth 32 = BitVec.ofNat 32 out.1.length :=
    BitVec.setWidth_ofNat_of_le (by decide) _
  have zeroLength : BitVec.ofNat 32 out.1.length = 0#32 → out.1 = [] := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  have q4 : q 4 = sp := by x_fact
  have q3 : q 3 = a + 8#64 := by x_fact
  have q5 : q 5 = sp := by x_fact
  have q12 : q 12 = stop := by x_fact
  have q14 : q 14 = a + 8#64 := by x_fact
  have joined : message out.1 =
      CompactSize.encode (UInt64.ofNat out.1.length) ++ out.1 := rfl
  have skip : out.1 = [] → ∀ {v : Nat → Word} {g' : Flags}, Forward v → v 3 = a + 8#64 →
      v 12 = stop → Keeps loopKept v u →
      Leads p lib ⟨coreAMD64ScriptsHashBase + 97#64, v, g', h2, fs⟩
        (Reached (after stop a) fs (Rounded p sp stop a (pre ++ message out.1) u heap)) := by
    intro none v g' forward v3 v12 kept
    refine (roundEnd (a := a) (stop := stop) codes forward v3 v12).mono fun t h => ?_
    obtain ⟨at_, tls, same, forward', q3', kept'⟩ := h
    refine ⟨at_, tls, ?_⟩
    rw [same]
    refine ⟨?_, changes2, frozen2, forward', q3', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [joined]
    simp only [none, List.append_nil, List.length_nil] at prior ⊢
    exact prior
  have send : Shown (reads p) 1 (out.2, out.1.length) →
      Apart (sp - 4112#64, 4216) (out.2, out.1.length) →
      ∀ {v : Nat → Word} {g' : Flags}, Forward v → v 4 = sp → v 3 = a + 8#64 → v 5 = sp →
      v 12 = stop → v 14 = out.2 → (v 2).setWidth 32 = BitVec.ofNat 32 out.1.length →
      Keeps loopKept v u →
      Leads p lib ⟨coreAMD64ScriptsHashBase + 84#64, v, g', h2, fs⟩
        (Reached (after stop a) fs (Rounded p sp stop a (pre ++ message out.1) u heap)) := by
    intro src gap v g' forward v4 v3 v5 v12 v14 v2 kept
    refine (roundWrite (a := a) (stop := stop) cover keep codes hasher stack prior textAt src
      gap total (by omega) forward v4 v3 v5 v12 v14 v2).mono fun t h => ?_
    obtain ⟨at_, tls, message', changes', frozen', forward', q3', kept'⟩ := h
    refine ⟨at_, tls, ?_, changes2.trans changes', frozen2.trans frozen', forward', q3',
      fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [joined]
    simpa only [List.append_assoc] using message'
  have back (y : BitVec 32) : (y.setWidth 64).setWidth 32 = y := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have code' := codes .scriptsHash
  x_run code' 80 84 97 160
  rw [narrowed]
  rcases place with ⟨inline, at_⟩ | ⟨long, ptr, own⟩
  · have value : w = BitVec.ofNat 64 out.1.length := by
      rcases sized with ⟨v, -⟩ | ⟨-, far⟩
      · exact v
      · omega
    subst value
    have part := part_slice (a := a + 8#64) (o := 0) (k := out.1.length) (n := 32) (by omega)
    rw [BitVec.add_zero] at part
    have src : Shown (reads p) 1 (out.2, out.1.length) := by
      rw [at_]
      have slice := owned_slice object (o := 0) (k := out.1.length) (by omega)
      rw [BitVec.add_zero] at slice
      exact ⟨Nat.mod_one _, slice.read⟩
    have gap : Apart (sp - 4112#64, 4216) (out.2, out.1.length) := by
      rw [at_]
      exact (objectGap.mono (by region)).mono_right part
    rw [half]
    refine leads_branch (fun _ => ?_) fun no => ?_
    rotate_left
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at no
      exact absurd inline no
    have code' := codes .scriptsHash
    x_run code' 84 97 160
    refine leads_branch (fun zero => ?_) fun more => ?_
    · exact skip (zeroLength (half.symm.trans zero)) (by x_fact) (by x_fact) (by x_fact)
        (by clear u3 u5 u12; x_keeps)
    · refine send src gap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, q14.trans at_.symm, half,
        by clear u3 u5 u12; x_keeps]
  · have value : w = BitVec.ofNat 64 (out.1.length + 29) := by
      rcases sized with ⟨-, short'⟩ | ⟨v, -⟩
      · omega
      · exact v
    subst value
    have more29 : (BitVec.ofNat 64 (out.1.length + 29)).setWidth 32 =
        BitVec.ofNat 32 (out.1.length + 29) :=
      BitVec.setWidth_ofNat_of_le (by decide) _
    have ptr' : readLE h2 (a + 8#64) 8 = out.2 := ptr2.trans ptr
    have src : Shown (reads p) 1 (out.2, out.1.length) := ⟨own.aligned, own.read⟩
    have gap : Apart (sp - 4112#64, 4216) (out.2, out.1.length) :=
      (dataGap long).mono (by region)
    rw [more29]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at yes
      exact absurd yes (by omega)
    have code' := codes .scriptsHash
    x_run code' 84 97 160
    rw [more29, BitVec.ofNat_add, BitVec.add_sub_cancel]
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none := congrArg (· - 29#32) zero
      simp only [BitVec.add_sub_cancel, BitVec.sub_self] at none
      exact skip (zeroLength none) (by x_fact) (by x_fact) (by x_fact)
        (by clear u3 u5 u12; x_keeps)
    have code' := codes .scriptsHash
    x_run code' 84 97 160
    refine send src gap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    exacts [by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, back _,
      by clear u3 u5 u12; x_keeps]

/-- The room that the messages of the scripts take. -/
private def weight (l : List (List UInt8 × Word)) : Nat :=
  (l.map fun o => 9 + o.1.length).sum

private theorem scriptsLoop (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (codes : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4216))
    (rows : ∀ j, ∀ lt : j < (out :: rest).length,
      Record p sp (a + BitVec.ofNat 64 (40 * j)) (out :: rest)[j] heap)
    (room : 40 * (out :: rest).length < 2 ^ 64) (prior : Buffered heap sp pre)
    (small : pre.length + weight (out :: rest) < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp)
    (u3 : u 3 = a + 8#64) (u5 : u 5 = sp)
    (u12 : u 12 = a + BitVec.ofNat 64 (40 * (out :: rest).length)) :
    Leads p lib ⟨coreAMD64ScriptsHashBase + 113#64, u, g, heap, fs⟩
      (Reached (coreAMD64ScriptsHashBase + 160#64) fs fun q after =>
        Buffered after sp (pre ++ (out :: rest).flatMap fun o => message o.1) ∧
          Changes (roundRanges sp) heap after ∧ Frozen (user p) heap after ∧ Forward q ∧
          Keeps loopKept q u) := by
  induction rest generalizing out a pre u g heap with
  | nil =>
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at small
    have row : Record p sp a out heap := by
      have h := rows 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at h
    refine (scriptsStep (stop := a + 40#64) cover keep codes hasher stack row prior
      (by omega) df u4 u3 u5 u12).mono fun t h => ?_
    obtain ⟨at_, tls, hashed, changes, frozen, forward, -, keeps⟩ := h
    unfold after at at_
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, tls, by simpa using hashed, changes, frozen, forward, keeps⟩
  | cons next more ih =>
    have length : (out :: next :: more).length = more.length + 2 := rfl
    have length' : (next :: more).length = more.length + 1 := rfl
    have split : weight (out :: next :: more) = 9 + out.1.length + weight (next :: more) := by
      simp only [weight, List.map_cons, List.sum_cons]
    have row : Record p sp a out heap := by
      have h := rows 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at h
    have far : a + BitVec.ofNat 64 (40 * (out :: next :: more).length) ≠ a + 40#64 :=
      offsets_apart (a := a) (i := 40 * (out :: next :: more).length) (j := 40)
        (by rw [length]; omega) room (by decide)
    refine (scriptsStep (stop := a + BitVec.ofNat 64 (40 * (out :: next :: more).length)) cover
      keep codes hasher stack row prior (by omega) df u4 u3 u5 u12).bind ?_
    rintro ⟨_, q, g', heap', _⟩ ⟨at_, tls, hashed, changes, frozen, forward, q3, keeps⟩
    dsimp only at at_ tls hashed changes frozen forward q3 keeps
    unfold after at at_
    rw [ite_eq_right far] at at_
    subst at_
    subst tls
    have tail : ∀ j, ∀ lt : j < (next :: more).length,
        Record p sp (a + 40#64 + BitVec.ofNat 64 (40 * j)) (next :: more)[j] heap' := by
      intro j lt
      have at_ : a + 40#64 + BitVec.ofNat 64 (40 * j) = a + BitVec.ofNat 64 (40 * (j + 1)) := by
        rw [BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add]
      rw [at_]
      exact (rows (j + 1) (Nat.succ_lt_succ lt)).across changes roundPart
    refine (ih (out := next) (a := a + 40#64) (u := q) (g := g') (codes := codes.frozen frozen)
      (hasher := hasher.frozen frozen) (rows := tail)
      (room := by rw [length']; rw [length] at room; omega) (prior := hashed) (small := ?_)
      (df := forward) (u4 := ?_) (u3 := q3 far) (u5 := ?_) (u12 := ?_)).mono fun t h => ?_
    · have prefix_ : (CompactSize.encode (UInt64.ofNat out.1.length)).length ≤ 9 :=
        CompactSize.encode_length_le _
      simp only [message, List.length_append]
      omega
    · rw [keeps 4 (by decide), u4]
    · rw [keeps 5 (by decide), u5]
    · rw [keeps 12 (by decide), u12, BitVec.add_assoc]
      exact next_rows
    · obtain ⟨at_, tls, hashed, changes', frozen', forward', keeps'⟩ := h
      refine ⟨at_, tls, ?_, changes.trans changes', frozen.trans frozen', forward', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at hashed
      exact hashed

/-- The records of the outputs, apart from the stack of the function. -/
private theorem records (outputs : OutputsAt (user p) H b outs m)
    (off : ∀ g ∈ outputRanges b outs, Apart (sp - 4112#64, 4264) g) :
    ∀ j, ∀ lt : j < outs.length, Record p sp (b + BitVec.ofNat 64 (40 * j)) outs[j] m := by
  intro j lt
  have row := outputs.rows j lt
  have count : 40 * outs.length ≤ largeLimit := outputs.small
  have whole8 : Owned (reads p) (writes p) 8 (b, 40 * outs.length) := outputs.own
  have at_ : b + BitVec.ofNat 64 (40 * j) + 8#64 = b + BitVec.ofNat 64 (40 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have part : Part (b + BitVec.ofNat 64 (40 * j + 8), 32) (b, 40 * outs.length) :=
    part_slice (by omega)
  have whole : Apart (sp - 4112#64, 4264) (b, 40 * outs.length) := off _ (.head _)
  have object : Owned (reads p) (writes p) 8 (b + BitVec.ofNat 64 (40 * j + 8), 32) := by
    have slice := owned_slice whole8 (o := 40 * j + 8) (k := 32) (by omega)
    refine ⟨⟨?_, slice.read⟩, slice.write⟩
    have word8 : b.toNat % 8 = 0 := whole8.aligned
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
    fun long => off _ (block long)⟩
  · rw [show b + BitVec.ofNat 64 (40 * j) + 36#64 =
      b + BitVec.ofNat 64 (40 * j + 8) + 28#64 by rw [← at_, BitVec.add_assoc (_ + _)]; rfl]
    exact row.size
  · rcases row.place with ⟨inline, same⟩ | ⟨long, pointer, own, -⟩
    · exact .inl ⟨inline, same.trans at_.symm⟩
    · exact .inr ⟨long, at_ ▸ pointer, own⟩

set_option maxRecDepth 65536 in
/-- `GetSpentScriptsSHA256` stores at RDI the SHA-256 of the scripts of the
outputs in the vector at RSI, each with its compact size. -/
theorem leads_spentScriptsHash (host : Host p lib fs)
    (codes : Linked p CoreInitAMD64.image m) (cover : lib.Covers (CoreSha.library p))
    (hasher : Linked p hasherImage m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8))
    (header : Owned (reads p) (writes p) 8 (r 6, 16)) (first : readLE m (r 6) 8 = b)
    (last : readLE m (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length))
    (outputs : OutputsAt (user p) H b outs m) (same : outs.map Prod.fst = scripts.map (·.code.val))
    (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4264#64, 4272) (r 7, 32))
    (headerGap : Apart (r 4 - 4264#64, 4272) (r 6, 16))
    (off : ∀ g ∈ outputRanges b outs, Apart (r 4 - 4264#64, 4272) g) :
    Leads p lib ⟨coreAMD64ScriptsHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ScriptsHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4264#64, 4264)] fun q heap => q 0 = r 7 ∧
          Spells (r 7) (Sha256.sha256 (encodeElems scripts)) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  have count : 40 * outs.length ≤ largeLimit := outputs.small
  have limit : largeLimit = 268435456 := rfl
  have all := records (sp := r 4 - 152#64) outputs (b := b) (outs := outs) (by
    intro g mem
    rw [show r 4 - 152#64 - 4112#64 = r 4 - 4264#64 by rw [BitVec.sub_sub]; rfl]
    exact (off g mem).mono (by region))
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
  x_run code' 113 160
  x_clear heap changes zeros
  have code' := codes .scriptsHash
  x_run code' 113 160
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q h1 changes1 prior
  have kept : Changes [(r 4 - 4264#64, 4264)] m h1 := by region
  have first1 : readLE h1 (r 6) 8 = b := (kept.read (by region)).trans first
  have last1 : readLE h1 (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) :=
    (kept.read (by region)).trans last
  have all1 : ∀ j, ∀ lt : j < outs.length,
      Record p (r 4 - 152#64) (b + BitVec.ofNat 64 (40 * j)) outs[j] h1 := by
    intro j lt
    refine (all j lt).across kept fun g mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    rw [show r 4 - 152#64 - 4112#64 = r 4 - 4264#64 by rw [BitVec.sub_sub]; rfl]
    region
  have code' := codes .scriptsHash
  x_run code' 113 160
  refine (?rounds : Leads p lib _ (Reached (coreAMD64ScriptsHashBase + 160#64) fs fun u out =>
    Buffered out (r 4 - 152#64) (outs.flatMap fun o => message o.1) ∧
      Changes (roundRanges (r 4 - 152#64)) h1 out ∧ Frozen (user p) h1 out ∧ Forward u ∧
      u 4 = r 4 - 152#64 ∧ u 5 = r 4 - 152#64 ∧ u 13 = r 7 ∧ Keeps [15] u r)).bind ?finish
  case rounds =>
    cases outs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.flatMap_nil] at prior ⊢
        exact prior
      all_goals x_fact
    | cons o os =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := offsets_apart (a := b) (i := 40 * (o :: os).length) (j := 0)
          (by rw [List.length_cons]; omega) (by omega) (by decide)
        rw [BitVec.add_zero] at far
        exact (far yes).elim
      have rounds : ∀ (u : Nat → Word) (g : Flags), Forward u → u 4 = r 4 - 152#64 →
          u 3 = b + 8#64 → u 5 = r 4 - 152#64 →
          u 12 = b + BitVec.ofNat 64 (40 * (o :: os).length) → u 13 = r 7 → Keeps [15] u r →
          Leads p lib ⟨coreAMD64ScriptsHashBase + 113#64, u, g, h1, fs⟩
            (Reached (coreAMD64ScriptsHashBase + 160#64) fs fun w out =>
              Buffered out (r 4 - 152#64) ((o :: os).flatMap fun o => message o.1) ∧
                Changes (roundRanges (r 4 - 152#64)) h1 out ∧ Frozen (user p) h1 out ∧
                Forward w ∧ w 4 = r 4 - 152#64 ∧ w 5 = r 4 - 152#64 ∧ w 13 = r 7 ∧
                Keeps [15] w r) := by
        intro u g forward u4 u3 u5 u12 u13 kept'
        have start : Buffered h1 (r 4 - 152#64) [] := by
          simp only [subLiteral] at prior ⊢
          exact prior
        have room152 : Owned (reads p) (writes p) 16 (r 4 - 152#64 - 4112#64, 4216) := by
          region
        refine (scriptsLoop cover keep codes hasher room152 all1 (by omega) start
          (by simp only [List.length_nil]; omega) forward u4 u3 u5 u12).mono fun t h => ?_
        obtain ⟨at_, tls, hashed, changes, frozen, forward', keeps⟩ := h
        refine ⟨at_, tls, by simpa using hashed, changes, frozen, forward',
          (keeps 4 (by decide)).trans u4, (keeps 5 (by decide)).trans u5,
          (keeps 13 (by decide)).trans u13, fun j mem => ?_⟩
        obtain rfl := List.mem_singleton.mp mem
        exact (keeps 15 (by decide)).trans (kept' 15 (by decide))
      have code' := codes .scriptsHash
      x_run code' 113 160
      refine rounds _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> x_fact
  case finish =>
    rintro ⟨_, u, g, out, _⟩ ⟨at_, tls, hashed, changes, frozen, forward, u4, u5, u13, kept'⟩
    dsimp only at at_ tls hashed changes frozen forward u4 u5 u13 kept'
    subst at_
    subst tls
    have codes := codes.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := codes .scriptsHash
    x_run code' 113 160
    x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
      (prior := by
        simp only [↓readPut, subLiteral] at hashed ⊢
        exact buffered_across hashed (rs := [(r 7, 32), (r 4 - 160#64, 8)]) (by region)
          (by region))
      with q h3 changes3 digest
    have code' := codes .scriptsHash
    x_run code' 113 160
    x_run code' 113 160
    x_return
    refine ⟨by x_fact, ?_⟩
    rw [result]
    exact digest

end BtcLean.Impl.ISA.X86.Chain
