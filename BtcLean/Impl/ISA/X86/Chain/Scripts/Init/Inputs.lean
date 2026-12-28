import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # The hashes over the inputs in Core on x86-64

  `GetPrevoutsSHA256` hashes the outpoint of every input and `GetSequencesSHA256`
  hashes every sequence number.

  Checked claims:
  * `leads_prevoutsHash`: the function stores the SHA-256 of all outpoints.
  * `leads_sequencesHash`: the function stores the SHA-256 of all sequence numbers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize (Codec encodeElems encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.RV64.Chain (InputAt VectorAt Rows Spells buffered_across spells_across
  spells_number changes_frozen some_rows more_rows next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {fs a sp : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {pre : List UInt8} {x : TxIn} {xs : List TxIn}

private theorem size_prevout (o : OutPoint) : (Codec.encode o).length = 36 := by
  rw [show Codec.encode o = o.txid.val ++ Codec.encode o.vout from rfl, List.length_append,
    Hash256.length_val]
  exact congrArg (32 + ·) (encodeBitVecLE_length 4 _)

private theorem size_word (n : UInt32) : (Codec.encode n).length = 4 := encodeBitVecLE_length 4 _

/-- The registers that the loops keep. -/
private abbrev loopKept : List Nat := [4, 5, 12, 13, 14, 15]

/-- The places of a loop over the inputs: the stack of the called functions, the
word for a number and the hasher. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4104#64, 4104), (sp + 12#64, 4), (sp + 16#64, 104)]

private theorem roundFrozen (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232))
    (changes : Changes (roundRanges sp) m heap) : Frozen (user p) m heap := by
  refine changes_frozen (p := user p) changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp - 4104#64, 4104))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 12#64, 4))
  · exact Owned.write (by region : Owned (reads p) (writes p) 1 (sp + 16#64, 104))

set_option maxRecDepth 65536 in
private theorem prevoutsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (code : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232)) (row : InputAt (user p) a x heap)
    (prior : Buffered heap (sp + 16#64) pre) (small : pre.length + 36 < 2 ^ 64) {stop : Word}
    (df : Forward u) (u4 : u 4 = sp) (u3 : u 3 = a) (u5 : u 5 = sp + 16#64) (u12 : u 12 = stop)
    (u14 : u 14 = sp + 12#64) :
    Leads p lib ⟨coreAMD64PrevoutsHashBase + 80#64, u, g, heap, fs⟩
      (Reached (if stop = a + 104#64 then coreAMD64PrevoutsHashBase + 128#64
          else coreAMD64PrevoutsHashBase + 80#64) fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode x.prevout) ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          q 3 = a + 104#64 ∧ Keeps loopKept q u) := by
  obtain ⟨⟨shown', fixed'⟩, txid, vout, _, _⟩ := row
  have shown : Shown (reads p) 8 (a, 104) := shown'
  have fixed : Fixed (writes p) (a, 104) := fixed'
  have code' := code .prevoutsHash
  x_run code' 128
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 1)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp - 8#64, 8)]) (by region) (by region))
    (text := by
      simp only [↓readPut]
      exact spells_across txid (rs := [(sp - 8#64, 8)]) (by region) x.prevout.txid.length_val
        (by region))
    (length := x.prevout.txid.length_val) (small := by omega) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .prevoutsHash
  x_run code' 128
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 4)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 12#64, 4), (sp - 8#64, 8)]) (by region)
        (by region))
    (text := spells_number (x := x.prevout.vout) (by x_fact; rw [BitVec.ushiftRight_zero,
      narrow_wide]))
    (length := size_word _) (small := by
      simp only [List.length_append, Hash256.length_val]; omega) with q h2 changes2 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .prevoutsHash
  x_run code' 128
  have changes : Changes (roundRanges sp) heap h2 := by region
  refine .done ⟨by split <;> rfl, rfl, ?_⟩
  dsimp only
  refine ⟨?_, changes, roundFrozen stack changes, by x_fact, by x_fact, by x_keeps⟩
  rw [show Codec.encode x.prevout = x.prevout.txid.val ++ Codec.encode x.prevout.vout from rfl,
    ← List.append_assoc]
  exact prior

set_option maxRecDepth 65536 in
private theorem sequencesStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (code : Linked p CoreInitAMD64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4232)) (row : InputAt (user p) a x heap)
    (prior : Buffered heap (sp + 16#64) pre) (small : pre.length + 36 < 2 ^ 64) {stop : Word}
    (df : Forward u) (u4 : u 4 = sp) (u3 : u 3 = a) (u5 : u 5 = sp + 16#64) (u12 : u 12 = stop)
    (u13 : u 13 = sp + 12#64) :
    Leads p lib ⟨coreAMD64SequencesHashBase + 80#64, u, g, heap, fs⟩
      (Reached (if stop = a + 104#64 then coreAMD64SequencesHashBase + 112#64
          else coreAMD64SequencesHashBase + 80#64) fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode x.sequence) ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          q 3 = a + 104#64 ∧ Keeps loopKept q u) := by
  obtain ⟨⟨shown', fixed'⟩, _, _, _, sequence⟩ := row
  have shown : Shown (reads p) 8 (a, 104) := shown'
  have fixed : Fixed (writes p) (a, 104) := fixed'
  have code' := code .sequencesHash
  x_run code' 112
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 4)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 12#64, 4), (sp - 8#64, 8)]) (by region)
        (by region))
    (text := spells_number (x := x.sequence) (by x_fact; rw [BitVec.ushiftRight_zero,
      narrow_wide]))
    (length := size_word _) (small := by omega) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .sequencesHash
  x_run code' 112
  have changes : Changes (roundRanges sp) heap h1 := by region
  refine .done ⟨by split <;> rfl, rfl, ?_⟩
  dsimp only
  exact ⟨prior, changes, roundFrozen stack changes, by x_fact, by x_fact, by x_keeps⟩

private theorem encode_map {α β : Type} [Codec β] (g : α → β) : ∀ l : List α,
    encodeElems (l.map g) = l.flatMap fun x => Codec.encode (g x)
  | [] => rfl
  | _ :: l => by
    rw [List.map_cons, List.flatMap_cons, ← encode_map g l]
    rfl

/-- A loop over the inputs whose round hashes `f` of one record. The register `w`
holds the word for a number. -/
private theorem inputsLoop {m0 : Memory} {head done : Word} {f' : TxIn → List UInt8} {w : Nat}
    (width : ∀ x, (f' x).length ≤ 36) (held : w ∈ loopKept)
    (step : ∀ {heap : Memory} {u : Nat → Word} {g : Flags} {pre : List UInt8} {x : TxIn}
      {a : Word} (stop : Word), Frozen (user p) m0 heap → InputAt (user p) a x heap →
      Buffered heap (sp + 16#64) pre → pre.length + 36 < 2 ^ 64 → Forward u → u 4 = sp →
      u 3 = a → u 5 = sp + 16#64 → u 12 = stop → u w = sp + 12#64 →
      Leads p lib ⟨head, u, g, heap, fs⟩
        (Reached (if stop = a + 104#64 then done else head) fs fun q out =>
          Buffered out (sp + 16#64) (pre ++ f' x) ∧ Changes (roundRanges sp) heap out ∧
            Frozen (user p) heap out ∧ Forward q ∧ q 3 = a + 104#64 ∧ Keeps loopKept q u))
    (start : Frozen (user p) m0 heap) (rows : Rows (user p) (InputAt (user p)) 104 a (x :: xs) heap)
    (room : a.toNat + 104 * (x :: xs).length < 2 ^ 63) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 36 * (x :: xs).length < 2 ^ 64) (df : Forward u) (u4 : u 4 = sp)
    (u3 : u 3 = a) (u5 : u 5 = sp + 16#64)
    (u12 : u 12 = a + BitVec.ofNat 64 (104 * (x :: xs).length)) (uw : u w = sp + 12#64) :
    Leads p lib ⟨head, u, g, heap, fs⟩
      (Reached done fs fun q out =>
        Buffered out (sp + 16#64) (pre ++ (x :: xs).flatMap f') ∧
          Changes (roundRanges sp) heap out ∧ Frozen (user p) heap out ∧ Forward q ∧
          Keeps loopKept q u) := by
  induction xs generalizing x a pre u g heap with
  | nil =>
    simp only [List.length_cons, List.length_nil] at small
    refine (step (a + 104#64) start rows.1 prior (by omega) df u4 u3 u5 u12 uw).mono fun t h => ?_
    obtain ⟨at_, tls, message, changes, frozen, forward, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, tls, by simpa using message, changes, frozen, forward, keeps⟩
  | cons y ys ih =>
    have length : (x :: y :: ys).length = ys.length + 2 := rfl
    refine (step _ start rows.1 prior (by omega) df u4 u3 u5 u12 uw).bind ?_
    rintro ⟨_, q, g', heap', _⟩ ⟨at_, tls, message, changes, frozen, forward, q3, keeps⟩
    dsimp only at at_ tls message changes frozen forward q3 keeps
    rw [ite_eq_right fun eq => more_rows (by decide) (length ▸ room) (length ▸ eq)] at at_
    subst at_
    subst tls
    refine (ih (x := y) (a := a + 104#64) (u := q) (g := g') (start := start.trans frozen)
      (rows := rows.2.frozen frozen) (room := next_room room) (prior := message) (small := ?_)
      (df := forward) (u4 := ?_) (u3 := q3) (u5 := ?_) (u12 := ?_) (uw := ?_)).mono fun t h => ?_
    · have := width x
      rw [length] at small
      simp only [List.length_append, List.length_cons]
      omega
    · rw [keeps 4 (by decide), u4]
    · rw [keeps 5 (by decide), u5]
    · rw [keeps 12 (by decide), u12, BitVec.add_assoc]
      exact next_rows
    · rw [keeps w held, uw]
    · obtain ⟨at_, tls, message, changes', frozen', forward', keeps'⟩ := h
      refine ⟨at_, tls, ?_, changes.trans changes', frozen.trans frozen', forward', fun j mem =>
        (keeps' j mem).trans (keeps j mem)⟩
      rw [List.append_assoc] at message
      exact message

set_option maxRecDepth 65536 in
/-- `GetPrevoutsSHA256` stores the SHA-256 of the outpoints of the vector of
inputs at RSI at RDI. -/
theorem leads_prevoutsHash (host : Host p lib fs) (code : Linked p CoreInitAMD64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
    (top : Shown (reads p) 8 (r 4, 8))
    (vector : VectorAt (user p) (InputAt (user p)) 104 (r 6) xs m)
    (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4280#64, 4288) (r 7, 32)) :
    Leads p lib ⟨coreAMD64PrevoutsHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64PrevoutsHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4280#64, 4280)] fun q heap => q 0 = r 7 ∧
          Spells (r 7) (Sha256.sha256 (encodeElems (xs.map (·.prevout)))) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain ⟨⟨shown', fixed'⟩, b, first, last, room, rows⟩ := vector
  have shown : Shown (reads p) 8 (r 6, 24) := shown'
  have fixed : Fixed (writes p) (r 6, 24) := fixed'
  have code' := code .prevoutsHash
  x_run code' 80 128
  x_clear heap changes zeros
  have code' := code .prevoutsHash
  x_run code' 80 128
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q h1 changes1 prior
  have total : Changes [(r 4 - 4280#64, 4280)] m h1 := by region
  have same : Frozen (user p) m h1 :=
    changes_frozen (p := user p) total (by simpa using stack.write)
  have header : RV64.Chain.Given (user p) 8 (r 6, 24) := ⟨shown', fixed'⟩
  have first' : readLE h1 (r 6) 8 = b := by
    have := header.field same 0 8 (by decide)
    simp only [BitVec.add_zero] at this
    exact this.trans first
  have last' : readLE h1 (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (104 * xs.length) :=
    (header.field same 8 8 (by decide)).trans last
  have code' := code .prevoutsHash
  x_run code' 80 128
  refine (?rounds : Leads p lib _ (Reached (coreAMD64PrevoutsHashBase + 128#64) fs fun u out =>
    Buffered out (r 4 - 152#64) (encodeElems (xs.map (·.prevout))) ∧
      Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧ Forward u ∧
      u 4 = r 4 - 168#64 ∧ u 5 = r 4 - 152#64 ∧ u 13 = r 7 ∧ Keeps [15] u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.map_nil, encodeElems] at prior ⊢
        exact prior
      all_goals x_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · exact absurd yes (some_rows (step := 104) (n := xs.length) (by decide) room)
      have rounds : ∀ (u : Nat → Word) (g : Flags), Forward u → u 4 = r 4 - 168#64 →
          u 3 = b → u 5 = r 4 - 168#64 + 16#64 →
          u 12 = b + BitVec.ofNat 64 (104 * (x :: xs).length) → u 14 = r 4 - 168#64 + 12#64 →
          u 13 = r 7 → Keeps [15] u r →
          Leads p lib ⟨coreAMD64PrevoutsHashBase + 80#64, u, g, h1, fs⟩
            (Reached (coreAMD64PrevoutsHashBase + 128#64) fs fun w out =>
              Buffered out (r 4 - 152#64) (encodeElems ((x :: xs).map (·.prevout))) ∧
                Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧
                Forward w ∧ w 4 = r 4 - 168#64 ∧ w 5 = r 4 - 152#64 ∧ w 13 = r 7 ∧
                Keeps [15] w r) := by
        intro u g forward u4 u3 u5 u12 u14 u13 kept
        have start : Buffered h1 (r 4 - 168#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc] at prior ⊢
          exact prior
        have room168 : Owned (reads p) (writes p) 16 (r 4 - 168#64 - 4112#64, 4232) := by region
        refine (inputsLoop (f' := fun x => Codec.encode x.prevout) (m0 := h1) (w := 14)
          (fun x => Nat.le_of_eq (size_prevout x.prevout)) (by decide)
          (fun _ frozen row prior small df u4 u3 u5 u12 u14 =>
            prevoutsStep cover keep (code.frozen frozen) (hasher.frozen frozen) room168 row prior
              small df u4 u3 u5 u12 u14)
          .refl rows room start (by simp only [List.length_nil]; omega) forward u4 u3 u5 u12
          u14).mono fun t h => ?_
        obtain ⟨at_, tls, message, changes, frozen, forward', keeps⟩ := h
        refine ⟨at_, tls, ?_, changes, frozen, forward', (keeps 4 (by decide)).trans u4, ?_,
          (keeps 13 (by decide)).trans u13, fun j mem => ?_⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at message ⊢
          rw [encode_map]
          exact message
        · rw [keeps 5 (by decide), u5]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
        · obtain rfl := List.mem_singleton.mp mem
          exact (keeps 15 (by decide)).trans (kept 15 (by decide))
      x_run code' 80 128
      refine rounds _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> x_fact
  case finish =>
    rintro ⟨_, u, g, out, _⟩ ⟨at_, tls, message, changes, frozen, forward, u4, u5, u13, kept⟩
    dsimp only at at_ tls message changes frozen forward u4 u5 u13 kept
    subst at_
    subst tls
    have code := code.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := code .prevoutsHash
    x_run code' 80 128
    x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
      (prior := by
        simp only [↓readPut, subLiteral] at message ⊢
        exact buffered_across message (rs := [(r 7, 32), (r 4 - 176#64, 8)]) (by region)
          (by region))
      with q h3 changes3 digest
    have code' := code .prevoutsHash
    x_run code' 80 128
    x_run code' 80 128
    x_return
    exact ⟨by x_fact, digest⟩

set_option maxRecDepth 65536 in
/-- `GetSequencesSHA256` stores the SHA-256 of the sequence numbers of the
vector of inputs at RSI at RDI. -/
theorem leads_sequencesHash (host : Host p lib fs) (code : Linked p CoreInitAMD64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
    (top : Shown (reads p) 8 (r 4, 8))
    (vector : VectorAt (user p) (InputAt (user p)) 104 (r 6) xs m)
    (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4280#64, 4288) (r 7, 32)) :
    Leads p lib ⟨coreAMD64SequencesHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SequencesHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4280#64, 4280)] fun q heap => q 0 = r 7 ∧
          Spells (r 7) (Sha256.sha256 (encodeElems (xs.map (·.sequence)))) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain ⟨⟨shown', fixed'⟩, b, first, last, room, rows⟩ := vector
  have shown : Shown (reads p) 8 (r 6, 24) := shown'
  have fixed : Fixed (writes p) (r 6, 24) := fixed'
  have code' := code .sequencesHash
  x_run code' 80 112
  x_clear heap changes zeros
  have code' := code .sequencesHash
  x_run code' 80 112
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q h1 changes1 prior
  have total : Changes [(r 4 - 4280#64, 4280)] m h1 := by region
  have same : Frozen (user p) m h1 :=
    changes_frozen (p := user p) total (by simpa using stack.write)
  have header : RV64.Chain.Given (user p) 8 (r 6, 24) := ⟨shown', fixed'⟩
  have first' : readLE h1 (r 6) 8 = b := by
    have := header.field same 0 8 (by decide)
    simp only [BitVec.add_zero] at this
    exact this.trans first
  have last' : readLE h1 (r 6 + 8#64) 8 = b + BitVec.ofNat 64 (104 * xs.length) :=
    (header.field same 8 8 (by decide)).trans last
  have code' := code .sequencesHash
  x_run code' 80 112
  refine (?rounds : Leads p lib _ (Reached (coreAMD64SequencesHashBase + 112#64) fs fun u out =>
    Buffered out (r 4 - 152#64) (encodeElems (xs.map (·.sequence))) ∧
      Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧ Forward u ∧
      u 4 = r 4 - 168#64 ∧ u 5 = r 4 - 152#64 ∧ u 14 = r 7 ∧ Keeps [15] u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.map_nil, encodeElems] at prior ⊢
        exact prior
      all_goals x_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · exact absurd yes (some_rows (step := 104) (n := xs.length) (by decide) room)
      have rounds : ∀ (u : Nat → Word) (g : Flags), Forward u → u 4 = r 4 - 168#64 →
          u 3 = b → u 5 = r 4 - 168#64 + 16#64 →
          u 12 = b + BitVec.ofNat 64 (104 * (x :: xs).length) → u 13 = r 4 - 168#64 + 12#64 →
          u 14 = r 7 → Keeps [15] u r →
          Leads p lib ⟨coreAMD64SequencesHashBase + 80#64, u, g, h1, fs⟩
            (Reached (coreAMD64SequencesHashBase + 112#64) fs fun w out =>
              Buffered out (r 4 - 152#64) (encodeElems ((x :: xs).map (·.sequence))) ∧
                Changes (roundRanges (r 4 - 168#64)) h1 out ∧ Frozen (user p) h1 out ∧
                Forward w ∧ w 4 = r 4 - 168#64 ∧ w 5 = r 4 - 152#64 ∧ w 14 = r 7 ∧
                Keeps [15] w r) := by
        intro u g forward u4 u3 u5 u12 u13 u14 kept
        have start : Buffered h1 (r 4 - 168#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc] at prior ⊢
          exact prior
        have room168 : Owned (reads p) (writes p) 16 (r 4 - 168#64 - 4112#64, 4232) := by region
        refine (inputsLoop (f' := fun x => Codec.encode x.sequence) (m0 := h1) (w := 13)
          (fun x => by rw [size_word]; omega) (by decide)
          (fun _ frozen row prior small df u4 u3 u5 u12 u13 =>
            sequencesStep cover keep (code.frozen frozen) (hasher.frozen frozen) room168 row prior
              small df u4 u3 u5 u12 u13)
          .refl rows room start (by simp only [List.length_nil]; omega) forward u4 u3 u5 u12
          u13).mono fun t h => ?_
        obtain ⟨at_, tls, message, changes, frozen, forward', keeps⟩ := h
        refine ⟨at_, tls, ?_, changes, frozen, forward', (keeps 4 (by decide)).trans u4, ?_,
          (keeps 14 (by decide)).trans u14, fun j mem => ?_⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at message ⊢
          rw [encode_map]
          exact message
        · rw [keeps 5 (by decide), u5]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
        · obtain rfl := List.mem_singleton.mp mem
          exact (keeps 15 (by decide)).trans (kept 15 (by decide))
      x_run code' 80 112
      refine rounds _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> x_fact
  case finish =>
    rintro ⟨_, u, g, out, _⟩ ⟨at_, tls, message, changes, frozen, forward, u4, u5, u14, kept⟩
    dsimp only at at_ tls message changes frozen forward u4 u5 u14 kept
    subst at_
    subst tls
    have code := code.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := code .sequencesHash
    x_run code' 80 112
    x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
      (prior := by
        simp only [↓readPut, subLiteral] at message ⊢
        exact buffered_across message (rs := [(r 7, 32), (r 4 - 176#64, 8)]) (by region)
          (by region))
      with q h3 changes3 digest
    have code' := code .sequencesHash
    x_run code' 80 112
    x_run code' 80 112
    x_return
    exact ⟨by x_fact, digest⟩

end BtcLean.Impl.ISA.X86.Chain
