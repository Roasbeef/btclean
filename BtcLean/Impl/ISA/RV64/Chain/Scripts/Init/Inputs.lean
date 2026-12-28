import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Objects.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The hashes over the inputs in Core on RV64

  `GetPrevoutsSHA256` hashes the outpoint of every input and `GetSequencesSHA256`
  hashes every sequence number.

  Checked claims:
  * `leads_prevoutsHash`: the function stores the SHA-256 of all outpoints.
  * `leads_sequencesHash`: the function stores the SHA-256 of all sequence numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize (Codec encodeElems encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {cell a sp dst : Word} {m heap : Memory}
  {r u : Nat → Word} {pre : List UInt8} {x : TxIn} {xs : List TxIn}

private theorem size_prevout (o : OutPoint) : (Codec.encode o).length = 36 := by
  rw [show Codec.encode o = o.txid.val ++ Codec.encode o.vout from rfl, List.length_append,
    Hash256.length_val]
  exact congrArg (32 + ·) (encodeBitVecLE_length 4 _)

private theorem size_word (n : UInt32) : (Codec.encode n).length = 4 := encodeBitVecLE_length 4 _

/-- The registers that the loops keep. -/
private abbrev loopKept : List Nat := [2, 9, 19, 20, 21, 3, 4, 22, 23, 24, 25, 26, 27]

/-- The saved registers that a hash function does not use. -/
private abbrev idle : List Nat := [3, 4, 22, 23, 24, 25, 26, 27]

/-- The places of a loop over the inputs: the hasher, the word for a number and
the stack of the called functions. -/
private abbrev roundRanges (sp : Word) : List (Word × Nat) :=
  [(sp - 4096#64, 4096), (sp + 12#64, 4), (sp + 16#64, 104)]

private theorem roundFrozen (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288))
    (changes : Changes (roundRanges sp) m heap) : Frozen p m heap := by
  have top : Span p.writable (sp - 4096#64) 4288 := stack.write
  refine Frozen.changes changes fun r own => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl | rfl
  · exact Owned.write (by region : Owned p.readable p.writable 16 (sp - 4096#64, 4096))
  · exact Owned.write (by region : Owned p.readable p.writable 4 (sp + 12#64, 4))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (sp + 16#64, 104))

set_option maxRecDepth 65536 in
private theorem prevoutsStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (code : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288)) (row : InputAt p a x heap)
    (prior : Buffered heap (sp + 16#64) pre) (small : pre.length + 36 < 2 ^ 64) {stop : Word}
    (u2 : u 2 = sp) (u8 : u 8 = a) (u9 : u 9 = sp + 16#64) (u18 : u 18 = stop)
    (u19 : u 19 = sp + 12#64) :
    Leads p lib ⟨coreRV64PrevoutsHashBase + 86#64, u, heap⟩
      (Reached (if stop = a + 104#64 then coreRV64PrevoutsHashBase + 120#64
          else coreRV64PrevoutsHashBase + 86#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode x.prevout) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 104#64 ∧
          Keeps (18 :: loopKept) q u) := by
  obtain ⟨⟨shown, fixed⟩, txid, vout, _, _⟩ := row
  have code' := code .prevoutsHash
  rv_run code' 120
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) (text := txid)
    (length := x.prevout.txid.length_val) (small := by omega) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .prevoutsHash
  rv_run code' 120
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 4)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 12#64, 4)]) (by rv_fact) (by region))
    (text := spells_number (x := x.prevout.vout)
      (by rv_fact; rw [BitVec.ushiftRight_zero, narrow_signed]))
    (length := size_word _) (small := by
      simp only [List.length_append, Hash256.length_val]; omega) with q h2 changes2 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .prevoutsHash
  rv_run code' 120
  have changes : Changes (roundRanges sp) heap h2 := by region
  refine .done ⟨rfl, ?_⟩
  dsimp only
  refine ⟨?_, changes, roundFrozen stack changes, by rv_fact, by rv_keeps⟩
  rw [show Codec.encode x.prevout = x.prevout.txid.val ++ Codec.encode x.prevout.vout from rfl,
    ← List.append_assoc]
  exact prior

set_option maxRecDepth 65536 in
private theorem sequencesStep (cover : lib.Covers (CoreSha.library p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (code : Linked p CoreInitRV64.image heap) (hasher : Linked p hasherImage heap)
    (stack : Owned p.readable p.writable 16 (sp - 4096#64, 4288)) (row : InputAt p a x heap)
    (prior : Buffered heap (sp + 16#64) pre) (small : pre.length + 36 < 2 ^ 64) {stop : Word}
    (u2 : u 2 = sp) (u8 : u 8 = a) (u9 : u 9 = sp + 16#64) (u18 : u 18 = stop)
    (u19 : u 19 = sp + 12#64) :
    Leads p lib ⟨coreRV64SequencesHashBase + 86#64, u, heap⟩
      (Reached (if stop = a + 104#64 then coreRV64SequencesHashBase + 108#64
          else coreRV64SequencesHashBase + 86#64) fun q out =>
        Buffered out (sp + 16#64) (pre ++ Codec.encode x.sequence) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ q 8 = a + 104#64 ∧
          Keeps (18 :: loopKept) q u) := by
  obtain ⟨⟨shown, fixed⟩, _, _, _, sequence⟩ := row
  have code' := code .sequencesHash
  rv_run code' 108
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 4)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(sp + 12#64, 4)]) (by rv_fact) (by region))
    (text := spells_number (x := x.sequence)
      (by rv_fact; rw [BitVec.ushiftRight_zero, narrow_signed]))
    (length := size_word _) (small := by omega) with q h1 changes1 prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .sequencesHash
  rv_run code' 108
  have changes : Changes (roundRanges sp) heap h1 := by region
  refine .done ⟨rfl, ?_⟩
  dsimp only
  exact ⟨prior, changes, roundFrozen stack changes, by rv_fact, by rv_keeps⟩

private theorem encode_map {α β : Type} [Codec β] (g : α → β) : ∀ l : List α,
    encodeElems (l.map g) = l.flatMap fun x => Codec.encode (g x)
  | [] => rfl
  | _ :: l => by
    rw [List.map_cons, List.flatMap_cons, ← encode_map g l]
    rfl

/-- A loop over the inputs whose round hashes `f` of one record. -/
private theorem inputsLoop {m0 : Memory} {head done : Word} {f : TxIn → List UInt8}
    (width : ∀ x, (f x).length ≤ 36)
    (step : ∀ {heap : Memory} {u : Nat → Word} {pre : List UInt8} {x : TxIn} {a : Word}
      (stop : Word), Frozen p m0 heap → InputAt p a x heap → Buffered heap (sp + 16#64) pre →
      pre.length + 36 < 2 ^ 64 → u 2 = sp → u 8 = a → u 9 = sp + 16#64 → u 18 = stop →
      u 19 = sp + 12#64 → Leads p lib ⟨head, u, heap⟩
        (Reached (if stop = a + 104#64 then done else head) fun q out =>
          Buffered out (sp + 16#64) (pre ++ f x) ∧ Changes (roundRanges sp) heap out ∧
            Frozen p heap out ∧ q 8 = a + 104#64 ∧ Keeps (18 :: loopKept) q u))
    (start : Frozen p m0 heap) (rows : Rows p (InputAt p) 104 a (x :: xs) heap)
    (room : a.toNat + 104 * (x :: xs).length < 2 ^ 63) (prior : Buffered heap (sp + 16#64) pre)
    (small : pre.length + 36 * (x :: xs).length < 2 ^ 64) (u2 : u 2 = sp) (u8 : u 8 = a)
    (u9 : u 9 = sp + 16#64) (u18 : u 18 = a + BitVec.ofNat 64 (104 * (x :: xs).length))
    (u19 : u 19 = sp + 12#64) :
    Leads p lib ⟨head, u, heap⟩
      (Reached done fun q out =>
        Buffered out (sp + 16#64) (pre ++ (x :: xs).flatMap f) ∧
          Changes (roundRanges sp) heap out ∧ Frozen p heap out ∧ Keeps loopKept q u) := by
  induction xs generalizing x a pre u heap with
  | nil =>
    simp only [List.length_cons, List.length_nil] at small
    refine (step (a + 104#64) start rows.1 prior (by omega) u2 u8 u9 u18 u19).mono fun t h => ?_
    obtain ⟨at_, message, changes, frozen, -, keeps⟩ := h
    rw [ite_eq_left rfl] at at_
    exact ⟨at_, by simpa using message, changes, frozen,
      fun j mem => keeps j (List.mem_cons_of_mem _ mem)⟩
  | cons y ys ih =>
    have length : (x :: y :: ys).length = ys.length + 2 := rfl
    refine (step _ start rows.1 prior (by omega) u2 u8 u9 u18 u19).bind ?_
    rintro ⟨_, q, h⟩ ⟨at_, message, changes, frozen, q8, keeps⟩
    dsimp only at at_ message changes frozen q8 keeps
    rw [ite_eq_right fun eq => more_rows (by decide) (length ▸ room) (length ▸ eq)] at at_
    subst at_
    refine (ih (x := y) (a := a + 104#64) (u := q) (start := start.trans frozen)
      (rows := rows.2.frozen frozen) (room := next_room room) (prior := message) (small := ?_)
      (u2 := ?_) (u8 := q8) (u9 := ?_) (u18 := ?_) (u19 := ?_)).mono fun t h => ?_
    · have := width x
      rw [length] at small
      simp only [List.length_append, List.length_cons]
      omega
    · rw [keeps 2 (by decide), u2]
    · rw [keeps 9 (by decide), u9]
    · rw [keeps 18 (by decide), u18, BitVec.add_assoc]
      exact next_rows
    · rw [keeps 19 (by decide), u19]
    · obtain ⟨at_, message, changes', frozen', keeps'⟩ := h
      refine ⟨at_, ?_, changes.trans changes', frozen.trans frozen', fun j mem =>
        (keeps' j mem).trans (keeps j (List.mem_cons_of_mem _ mem))⟩
      rw [List.append_assoc] at message
      exact message

set_option maxRecDepth 65536 in
/-- `GetPrevoutsSHA256` stores the SHA-256 of the outpoints of the vector of
inputs at A1 at A0. -/
theorem leads_prevoutsHash (host : Host p lib cell m) (code : Linked p CoreInitRV64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (vector : VectorAt p (InputAt p) 104 (r 11) xs m)
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4288#64, 4288) (r 10, 32)) :
    Leads p lib ⟨coreRV64PrevoutsHashBase, r, m⟩
      (Returned ⟨coreRV64PrevoutsHashBase, r, m⟩ [(r 10, 32), (r 2 - 4288#64, 4288)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) (Sha256.sha256 (encodeElems (xs.map (·.prevout)))) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  obtain ⟨⟨shown, fixed⟩, b, first, last, room, rows⟩ := vector
  have code' := code .prevoutsHash
  rv_run code' 86 120
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q h1 changes1 prior
  have code' := code .prevoutsHash
  rv_run code' 86 120
  refine (?rounds : Leads p lib _ (Reached (coreRV64PrevoutsHashBase + 120#64) fun u out =>
    Buffered out (r 2 - 176#64) (encodeElems (xs.map (·.prevout))) ∧
      Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
      u 2 = r 2 - 192#64 ∧ u 9 = r 2 - 176#64 ∧ u 20 = r 10 ∧ u 21 = cell ∧
      Keeps idle u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.map_nil, encodeElems]
        exact prior
      all_goals rv_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := some_rows (step := 104) (n := xs.length) (by decide) room
        exact (far yes).elim
      have rounds : ∀ u : Nat → Word, u 2 = r 2 - 192#64 → u 8 = b →
          u 9 = r 2 - 192#64 + 16#64 →
          u 18 = b + BitVec.ofNat 64 (104 * (x :: xs).length) → u 19 = r 2 - 192#64 + 12#64 →
          u 20 = r 10 → u 21 = cell → Keeps idle u r →
          Leads p lib ⟨coreRV64PrevoutsHashBase + 86#64, u, h1⟩
            (Reached (coreRV64PrevoutsHashBase + 120#64) fun w out =>
              Buffered out (r 2 - 176#64) (encodeElems ((x :: xs).map (·.prevout))) ∧
                Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
                w 2 = r 2 - 192#64 ∧ w 9 = r 2 - 176#64 ∧ w 20 = r 10 ∧ w 21 = cell ∧
                Keeps idle w r) := by
        intro u u2 u8 u9 u18 u19 u20 u21 kept
        have start : Buffered h1 (r 2 - 192#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
          exact prior
        have room192 : Owned p.readable p.writable 16 (r 2 - 192#64 - 4096#64, 4288) := by region
        refine (inputsLoop (f := fun x => Codec.encode x.prevout) (m0 := h1)
          (fun x => Nat.le_of_eq (size_prevout x.prevout))
          (fun _ frozen row prior small u2 u8 u9 u18 u19 =>
            prevoutsStep cover keep (code.frozen frozen) (hasher.frozen frozen) room192 row prior
              small u2 u8 u9 u18 u19)
          .refl rows room start (by simp only [List.length_nil]; omega) u2 u8 u9 u18
          u19).mono fun t h => ?_
        obtain ⟨at_, message, changes, frozen, keeps⟩ := h
        refine ⟨at_, ?_, changes, frozen, (keeps 2 (by decide)).trans u2, ?_,
          (keeps 20 (by decide)).trans u20, (keeps 21 (by decide)).trans u21, fun j mem =>
          (keeps j ((show idle ⊆ loopKept by decide) mem)).trans (kept j mem)⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at message
          rw [encode_map]
          simpa only [subLiteral] using message
        · rw [keeps 9 (by decide), u9]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
      rv_run code' 86 120
      refine rounds _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  case finish =>
    rintro ⟨_, u, out⟩ ⟨at_, message, changes, frozen, u2, u9, u20, u21, kept⟩
    dsimp only at at_ message changes frozen u2 u9 u20 u21 kept
    subst at_
    have code := code.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := code .prevoutsHash
    rv_run code' 86 120
    rv_call leads_clear fns (n := 32) (be := 8) with q h2 changes2 zeros
    have message := buffered_across message changes2 (by region)
    have code' := code .prevoutsHash
    rv_run code' 86 120
    rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
      (prior := by simp only [subLiteral] at message ⊢; exact message)
      with q h3 changes3 digest
    have code' := code .prevoutsHash
    rv_run code' 86 120
    rv_run code' 86 120
    rv_return
    exact ⟨by rv_fact, digest⟩

set_option maxRecDepth 65536 in
/-- `GetSequencesSHA256` stores the SHA-256 of the sequence numbers of the
vector of inputs at A1 at A0. -/
theorem leads_sequencesHash (host : Host p lib cell m) (code : Linked p CoreInitRV64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (vector : VectorAt p (InputAt p) 104 (r 11) xs m)
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4288#64, 4288) (r 10, 32)) :
    Leads p lib ⟨coreRV64SequencesHashBase, r, m⟩
      (Returned ⟨coreRV64SequencesHashBase, r, m⟩ [(r 10, 32), (r 2 - 4288#64, 4288)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) (Sha256.sha256 (encodeElems (xs.map (·.sequence)))) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  obtain ⟨⟨shown, fixed⟩, b, first, last, room, rows⟩ := vector
  have code' := code .sequencesHash
  rv_run code' 86 108
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q h1 changes1 prior
  have code' := code .sequencesHash
  rv_run code' 86 108
  refine (?rounds : Leads p lib _ (Reached (coreRV64SequencesHashBase + 108#64) fun u out =>
    Buffered out (r 2 - 176#64) (encodeElems (xs.map (·.sequence))) ∧
      Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
      u 2 = r 2 - 192#64 ∧ u 9 = r 2 - 176#64 ∧ u 20 = r 10 ∧ u 21 = cell ∧
      Keeps idle u r)).bind ?finish
  case rounds =>
    cases xs with
    | nil =>
      refine leads_branch (fun _ => ?_) fun no => ?_
      rotate_left
      · exact absurd (BitVec.add_zero b) no
      refine reached ⟨?_, .refl, .refl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [subLiteral, List.map_nil, encodeElems]
        exact prior
      all_goals rv_fact
    | cons x xs =>
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · have far := some_rows (step := 104) (n := xs.length) (by decide) room
        exact (far yes).elim
      have rounds : ∀ u : Nat → Word, u 2 = r 2 - 192#64 → u 8 = b →
          u 9 = r 2 - 192#64 + 16#64 →
          u 18 = b + BitVec.ofNat 64 (104 * (x :: xs).length) → u 19 = r 2 - 192#64 + 12#64 →
          u 20 = r 10 → u 21 = cell → Keeps idle u r →
          Leads p lib ⟨coreRV64SequencesHashBase + 86#64, u, h1⟩
            (Reached (coreRV64SequencesHashBase + 108#64) fun w out =>
              Buffered out (r 2 - 176#64) (encodeElems ((x :: xs).map (·.sequence))) ∧
                Changes (roundRanges (r 2 - 192#64)) h1 out ∧ Frozen p h1 out ∧
                w 2 = r 2 - 192#64 ∧ w 9 = r 2 - 176#64 ∧ w 20 = r 10 ∧ w 21 = cell ∧
                Keeps idle w r) := by
        intro u u2 u8 u9 u18 u19 u20 u21 kept
        have start : Buffered h1 (r 2 - 192#64 + 16#64) [] := by
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
          exact prior
        have room192 : Owned p.readable p.writable 16 (r 2 - 192#64 - 4096#64, 4288) := by region
        refine (inputsLoop (f := fun x => Codec.encode x.sequence) (m0 := h1)
          (fun x => by rw [size_word]; omega)
          (fun _ frozen row prior small u2 u8 u9 u18 u19 =>
            sequencesStep cover keep (code.frozen frozen) (hasher.frozen frozen) room192 row prior
              small u2 u8 u9 u18 u19)
          .refl rows room start (by simp only [List.length_nil]; omega) u2 u8 u9 u18
          u19).mono fun t h => ?_
        obtain ⟨at_, message, changes, frozen, keeps⟩ := h
        refine ⟨at_, ?_, changes, frozen, (keeps 2 (by decide)).trans u2, ?_,
          (keeps 20 (by decide)).trans u20, (keeps 21 (by decide)).trans u21, fun j mem =>
          (keeps j ((show idle ⊆ loopKept by decide) mem)).trans (kept j mem)⟩
        · simp only [subLiteral, addLiterals, BitVec.add_assoc, List.nil_append] at message
          rw [encode_map]
          simpa only [subLiteral] using message
        · rw [keeps 9 (by decide), u9]
          simp only [subLiteral, addLiterals, BitVec.add_assoc]
      rv_run code' 86 108
      refine rounds _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  case finish =>
    rintro ⟨_, u, out⟩ ⟨at_, message, changes, frozen, u2, u9, u20, u21, kept⟩
    dsimp only at at_ message changes frozen u2 u9 u20 u21 kept
    subst at_
    have code := code.frozen frozen
    have hasher := hasher.frozen frozen
    have code' := code .sequencesHash
    rv_run code' 86 108
    rv_call leads_clear fns (n := 32) (be := 8) with q h2 changes2 zeros
    have message := buffered_across message changes2 (by region)
    have code' := code .sequencesHash
    rv_run code' 86 108
    rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
      (prior := by simp only [subLiteral] at message ⊢; exact message)
      with q h3 changes3 digest
    have code' := code .sequencesHash
    rv_run code' 86 108
    rv_run code' 86 108
    rv_return
    exact ⟨by rv_fact, digest⟩

end BtcLean.Impl.ISA.RV64.Chain
