import BtcLean.Impl.ISA.RV64.Decode.ArenaMade
import BtcLean.Impl.ISA.RV64.Decode.CutTwo
import BtcLean.Impl.ISA.RV64.Decode.RowsRead

/-!
  # The loops over inputs and outputs in btcd's transaction reader

  Both loops fill an array of records and an array of pointers to them. The script of
  each record goes to the script buffer.

  Checked claims:

  * `leads_records`: the loop reads all records or returns an error, if one step reads
    one record or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Wide Go

variable {α : Type} [Codec α] {G : Program} {S : Given} {r : Nat → Word} {m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f A P at_ pc : Word} {cost rate spare size c : Nat}
  {out : (Nat → Word) → Memory → Prop} {fields : Word → Memory → Word → α → Prop}
  {blank : Word → Memory → Prop} {script : α → List UInt8}
  {regs : Nat → Nat → (Nat → Word) → Memory → Prop}

/-- One step of the loop at `at_` reads the record `i` of `c`, or the function returns
an error. The state `regs` depends on the index and on the number of staged bytes. -/
def RecordStep (G : Program) (S : Given) (r : Nat → Word) (ws old : List (Word × Nat))
    (cost rate spare size c : Nat) (m₀ : Memory) (f A P at_ pc : Word)
    (fields : Word → Memory → Word → α → Prop) (blank : Word → Memory → Prop)
    (script : α → List UInt8) (regs : Nat → Nat → (Nat → Word) → Memory → Prop)
    (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ i < c, ∀ (k : Nat) (m : Memory) (s : Arena) (bs : List UInt8) (u : Nat → Word)
    (R : List (Word × Nat)), TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k
      ((A + BitVec.ofNat 64 (size * i), size) :: (P + BitVec.ofNat 64 (8 * i), 8) :: R) m s bs →
    blank (A + BitVec.ofNat 64 (size * i)) m → regs i s.used u m →
    (Codec.decode (α := α) bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap) →
    (∀ (x : α) rest heap t p k' v, Codec.decode bs = some (x, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k'
        ((A + BitVec.ofNat 64 (size * i), size) :: (P + BitVec.ofNat 64 (8 * i), 8) :: R) heap t
          rest → fields (A + BitVec.ofNat 64 (size * i)) heap p x →
      readLE heap (P + BitVec.ofNat 64 (8 * i)) 8 = A + BitVec.ofNat 64 (size * i) →
      (∀ q ∈ (r 10, 64) :: (s.kept ++ R), Same q m heap) → Inside s.kept t.kept →
      Inside [(p, (script x).length)] t.kept → t.used = s.used + (script x).length →
      regs (i + 1) t.used v heap →
      Leads G.p G.lib ⟨at_, v, heap⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out)) →
    Leads G.p G.lib ⟨at_, u, m⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out)

/-- The loop reads the last `d` records. -/
theorem leads_records (frame : Framed size fields script)
    (step : RecordStep G S r ws old cost rate spare size c m₀ f A P at_ pc fields blank script
      regs out) (small : size * c < 2 ^ 63) (small' : 8 * c < 2 ^ 63)
    (keep : ∀ a m heap, blank a m → Same (a, size) m heap → blank a heap) :
    ∀ d i, i + d = c → ∀ (k : Nat) (m : Memory) (s : Arena) (bs : List UInt8) (u : Nat → Word)
      (xs : List α) (ps : Nat → Word),
    TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k ((A, size * c) :: (P, 8 * c) :: W) m s bs →
    xs.length = i → RowsRead size fields script m A P s.kept xs ps →
    (∀ j, i ≤ j → j < c → blank (A + BitVec.ofNat 64 (size * j)) m) → regs i s.used u m →
    (decodeElems (α := α) d bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap) →
    (∀ (ys : List α) rest heap t ps' k' v, decodeElems d bs = some (ys, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k' ((A, size * c) :: (P, 8 * c) :: W) heap t
        rest → RowsRead size fields script heap A P t.kept (xs ++ ys) ps' →
      (∀ q ∈ (r 10, 64) :: (s.kept ++ W), Same q m heap) → Inside s.kept t.kept →
      t.used = s.used + (ys.map fun y => (script y).length).sum → regs c t.used v heap →
      Leads G.p G.lib ⟨at_, v, heap⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out)) →
    Leads G.p G.lib ⟨at_, u, m⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  intro d
  induction d with
  | zero =>
    intro i eq k m s bs u xs ps st len rows blanks reg fail next
    obtain rfl : i = c := eq
    refine next [] bs m s ps k u rfl st (by rwa [List.append_nil]) (fun _ _ _ _ => rfl)
      (fun q mem x hit => ⟨q, mem, hit⟩) rfl reg
  | succ d ih =>
    intro i eq k m s bs u xs ps st len rows blanks reg fail next
    have lt : i < c := by omega
    have pairs := st.own.others
    have fit : size * i + size ≤ size * c := Nat.mul_le_mul_left size lt
    refine step i lt k m s bs u _ { st with own := st.own.cut lt small small' }
      (blanks i le_rfl lt) reg (fun none => fail ?_) ?_
    · simp only [decodeElems, Option.bind_eq_bind, none, Option.bind_none]
    intro x rest heap t p k' v found st' field ptr same inside text used reg'
    have kept q (mem : q ∈ s.kept) := same q (.tail _ (List.mem_append_left _ mem))
    have other q (mem : q ∈ otherRanges A P size c i) :=
      same q (.tail _ (List.mem_append_right _ (List.mem_append_left _ mem)))
    have rows' := (rows.same frame (by rw [len]; exact other _ (.head _))
      (by rw [len]; exact other _ (.tail _ (.tail _ (.head _)))) kept inside).snoc
        (x := x) (p := p) (by rwa [len]) text (by rwa [len])
    refine ih (i + 1) (by omega) k' heap t rest v (xs ++ [x]) _
      { st' with own := st'.own.uncut pairs lt } (by simp [len]) rows' ?_ reg' ?_ ?_
    · intro j low high
      refine keep _ _ _ (blanks j (by omega) high) fun y hit => ?_
      refine other _ (.tail _ (.head _)) y ?_
      have lower : size * i + size ≤ size * j := Nat.mul_le_mul_left size low
      have upper : size * j + size ≤ size * c := Nat.mul_le_mul_left size high
      unfold Hits at *
      dsimp only at *
      bv_omega
    · intro none
      refine fail ?_
      simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, none, Option.bind_none]
    · intro ys rest' heap' t' ps' k'' v' found' st'' rows'' same' inside' used' reg''
      refine next (x :: ys) rest' heap' t' ps' k'' v' ?_ st'' (by simpa using rows'') ?_ ?_ ?_ reg''
      · simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, found',
          Option.pure_def]
      · refine List.forall_mem_cons.mpr ⟨fun y hit => ?_, fun q mem y hit => ?_⟩
        · exact (same' _ (.head _) y hit).trans (same _ (.head _) y hit)
        rcases List.mem_append.mp mem with mem | mem
        · refine .trans ?_ (kept q mem y hit)
          obtain ⟨q', one, two⟩ := inside q mem y hit
          exact same' q' (.tail _ (List.mem_append_left _ one)) y two
        · refine (same' q (.tail _ (List.mem_append_right _ mem)) y hit).trans ?_
          exact same q (.tail _ (List.mem_append_right _ (List.mem_append_right _ mem))) y hit
      · intro q mem y hit
        obtain ⟨q', one, two⟩ := inside q mem y hit
        exact inside' q' one y two
      · rw [used', used, List.map_cons, List.sum_cons, Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.Decode
