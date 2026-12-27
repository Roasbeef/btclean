import BtcLean.Impl.ISA.RV64.Chain.TransactionSize

/-!
  # The serialized size of a transaction in Core on RV64

  `SerializeTransaction` adds the sizes of the version, the inputs, the
  outputs and the lock time to a counter. If the caller asks for witnesses and
  the transaction has some, it also adds the marker, the flag and the stacks.

  Checked claims:
  * `leads_transactionLength`: the counter grows by the length of the
    specified encoding, with or without witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell counter a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {flag last tx first count : Word}

/-- The function has returned with the size `n` added to the counter. -/
abbrev Measured (counter : Word) (r : Nat → Word) (m : Memory) (w : Word) : State → Prop :=
  Returned ⟨coreRV64TransactionLengthBase, r, m⟩ [(counter, 8), (r 2 - 160#64, 160)] fun _ heap =>
    readLE heap counter 8 = w

set_option maxRecDepth 65536 in
/-- The lock time and the return. -/
theorem lengthEnd (site : Site p counter r m) (frame : Measuring p lib cell counter r m w u heap) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 430#64, u, heap⟩
      (Measured counter r m (w + 4#64)) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .transactionLength
  rv_run code'
  rv_run code'
  rv_return
  rw [read_eight]

set_option maxRecDepth 65536 in
/-- The witness stacks if the flag is set. -/
theorem lengthWitness (site : Site p counter r m) {xs : List (List (List UInt8))}
    (frame : Measuring p lib cell counter r m w u heap) (fields : Fields flag last tx first count u)
    (rows : Rows p (StackAt p) 104 (first + 80#64) xs heap)
    (end_ : last = first + BitVec.ofNat 64 (104 * xs.length))
    (room : first.toNat + 104 * xs.length < 2 ^ 63) (size : count = BitVec.ofNat 64 xs.length) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 324#64, u, heap⟩
      (Measured counter r m
        (w + BitVec.ofNat 64 (if flag = 0#64 then 0 else stacksSize xs) + 4#64)) := by
  have frame' := frame
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨u9, u18, u19, u21, u23⟩ := fields
  have site' := site
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨_, _, itemShown, itemFixed, itemValue⟩ := inverses.words
  simp only [readMemory] at itemValue
  have code' := code .transactionLength
  rv_run code' 344 430
  refine leads_branch (fun off => ?_) fun on => ?_
  · rw [ite_eq_left off, BitVec.add_zero]
    refine lengthEnd (cell := cell) site' ?_
    constructor <;> rv_fact
  rw [ite_eq_right on]
  rv_run code' 344 430
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (end_.trans (BitVec.add_zero _)).symm no
    rw [show stacksSize [] = 0 from rfl, BitVec.add_zero]
    refine lengthEnd (cell := cell) site' ?_
    constructor <;> rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd (yes.trans end_).symm (some_rows (by decide) room))
      fun _ => ?_
    rv_run code' 344 430
    refine (stackLoop (cell := cell) (w := w) (i := 0) site' (by omega) (Nat.zero_add _) ?_ rows
      ?_ ?_ ?_ ?_).bind ?_
    case refine_6 =>
      rintro ⟨_, q, _⟩ ⟨pc, frame⟩
      dsimp only at pc frame
      subst pc
      exact lengthEnd site' frame
    · constructor <;> rv_fact
    case refine_4 =>
      rv_fact
      exact size
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The outputs. -/
theorem lengthOutputs (site : Site p counter r m) {xs : List TxOut}
    (frame : Measuring p lib cell counter r m w u heap) (fields : Fields flag last tx first count u)
    (vector : VectorAt p (OutputAt p) 40 (tx + 24#64) xs heap) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 204#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 324#64) fun u heap =>
        Measuring p lib cell counter r m
          (w + BitVec.ofNat 64 (prefixSize xs.length + outputsSize xs)) u heap ∧
        u 9 = flag ∧ u 18 = last ∧ u 21 = first ∧ u 23 = count) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨u9, u18, u19, u21, u23⟩ := fields
  have site' := site
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨_, ⟨itemShown, itemFixed, itemValue⟩, _⟩ := inverses.words
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := vector
  simp only [BitVec.add_assoc, addLiterals, readMemory] at begins ends itemValue
  have code' := code .transactionLength
  rv_run code' 324
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := xs.length) (by decide) (by omega)]
  have stream' : readLE heap (r 11 + 8#64) 8 = counter := by rv_fact
  rv_call leads_prefixSize with q heap changes _
  rename_i added
  rw [toNat_small (by omega), total] at added
  rv_run code' 282 324
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    rv_run code' 324
    refine reached ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show outputsSize [] = 0 from rfl, Nat.add_zero]
      constructor <;> rv_fact
    all_goals rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine outputLoop (cell := cell) (b := start) site' ?_ rows room ?_ ?_ ?_ ?_ ?_ rfl
      ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The inputs. -/
theorem lengthInputs (site : Site p counter r m) {xs : List TxIn}
    (frame : Measuring p lib cell counter r m w u heap)
    (vector : VectorAt p (InputAt p) 104 tx xs heap) (u9 : u 9 = flag) (u19 : u 19 = tx) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 74#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 204#64) fun u heap =>
        Measuring p lib cell counter r m
          (w + BitVec.ofNat 64 (prefixSize xs.length + inputsSize xs)) u heap ∧
        Fields flag (readLE m (tx + 8#64) 8) tx (readLE m tx 8) (BitVec.ofNat 64 xs.length) u) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  have site' := site
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨⟨itemShown, itemFixed, itemValue⟩, _, _⟩ := inverses.words
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := vector
  simp only [readMemory] at begins ends itemValue
  rw [begins, ends]
  have code' := code .transactionLength
  rv_run code' 204
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := xs.length) (by decide) (by omega)]
  have stream' : readLE heap (r 11 + 8#64) 8 = counter := by rv_fact
  rv_call leads_prefixSize with q heap changes _
  rename_i added
  rw [toNat_small (by omega), total] at added
  rv_run code' 154 204
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    refine reached ⟨?_, ?_⟩
    · rw [show inputsSize [] = 0 from rfl, Nat.add_zero]
      constructor <;> rv_fact
    · constructor <;> rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    rv_run code' 154 204
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine inputLoop (cell := cell) (w := w + BitVec.ofNat 64 (prefixSize (x :: xs).length))
      (b := start) site' ?_ ?_ rows room ?_ ?_ ?_ ?_ ?_ rfl
    · constructor <;> rv_fact
    · constructor <;> rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The marker and the flag. -/
theorem lengthMarker (site : Site p counter r m)
    (frame : Measuring p lib cell counter r m w u heap) (u19 : u 19 = tx) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 516#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 74#64) fun u heap =>
        Measuring p lib cell counter r m (w + 2#64) u heap ∧ u 9 = 1#64 ∧ u 19 = tx) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .transactionLength
  rv_run code' 74
  have stream' : readLE heap (r 11 + 8#64) 8 = counter := by rv_fact
  rv_call leads_prefixSize with q heap changes _
  rename_i added
  rw [show prefixSize (0#64).toNat = 1 from rfl, total] at added
  rv_run code' 74
  refine reached ⟨?_, ?_, ?_⟩
  · constructor <;> rv_fact
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The version, the marker and the flag. -/
theorem lengthStart {tx : Tx} {allow : Bool} (site : Site p counter r m)
    (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m) (inverses : Inverses p m)
    (object : Given p 8 (r 10, 128))
    (segwit : readLE m (r 10 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
    (choice : r 12 = if allow then 1#64 else 0#64) :
    Leads p lib ⟨coreRV64TransactionLengthBase, r, m⟩
      (Reached (coreRV64TransactionLengthBase + 74#64) fun u heap =>
        Measuring p lib cell counter r m
          (readLE m counter 8 + BitVec.ofNat 64 (if allow && tx.isSegWit then 6 else 4)) u heap ∧
        u 9 = (if allow && tx.isSegWit then 1#64 else 0#64) ∧ u 19 = r 10) := by
  have site' := site
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  obtain ⟨shown, fixed⟩ := object
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .transactionLength
  rv_run code' 74
  cases allow with
  | false =>
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine reached ⟨?_, ?_, ?_⟩
    · constructor <;> rv_fact
      rfl
    · rv_fact
      rfl
    · rv_fact
  | true =>
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    rv_run code' 74
    cases tx.isSegWit with
    | false =>
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      refine reached ⟨?_, ?_, ?_⟩
      · constructor <;> rv_fact
        rfl
      · rv_fact
        rfl
      · rv_fact
    | true =>
      refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
      rw [show BitVec.ofNat 64 (if (true && true) = true then 6 else 4) = 4#64 + 2#64 from rfl,
        ← BitVec.add_assoc]
      refine lengthMarker (cell := cell) site' ?_ ?_
      · constructor <;> rv_fact
      all_goals rv_fact

/-- The size that the caller asks for. -/
def wantedSize (allow : Bool) (tx : Tx) : Nat :=
  if allow then (Codec.encode tx).length else (Codec.encode tx.body).length

/-- The parts add up to the wanted size. -/
theorem wantedSize_eq (allow : Bool) (tx : Tx) (w : Word) :
    w + BitVec.ofNat 64 (if allow && tx.isSegWit then 6 else 4) +
      BitVec.ofNat 64 (prefixSize tx.body.inputs.val.length + inputsSize tx.body.inputs.val) +
      BitVec.ofNat 64 (prefixSize tx.body.outputs.val.length + outputsSize tx.body.outputs.val) +
      BitVec.ofNat 64 (if (if allow && tx.isSegWit then 1#64 else 0#64) = 0#64 then 0
        else stacksSize (witnessStacks tx)) + 4#64 =
    w + BitVec.ofNat 64 (wantedSize allow tx) := by
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine congrArg (w + BitVec.ofNat 64 ·) ?_
  unfold wantedSize
  rw [body_length, encode_length, coreSize]
  cases allow <;> cases tx.isSegWit <;>
    simp only [Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true,
      show ¬(1#64 = 0#64) by decide] <;> omega

/-- `SerializeTransaction` on a counting stream. -/
theorem leads_transactionLength {tx : Tx} {allow : Bool} (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (inverses : Inverses p m) (site : Site p counter r m)
    (object : TxAt p (r 10) tx m) (choice : r 12 = if allow then 1#64 else 0#64) :
    Leads p lib ⟨coreRV64TransactionLengthBase, r, m⟩
      (Measured counter r m (readLE m counter 8 + BitVec.ofNat 64 (wantedSize allow tx))) := by
  have host' := host
  obtain ⟨_, _, _, _, _, keep, _⟩ := host'
  rw [← wantedSize_eq]
  refine ((lengthStart site host code inverses object.object object.segwit choice).frozen
    keep).bind ?_
  rintro ⟨_, u, heap⟩ ⟨⟨pc, frame, u9, u19⟩, old⟩
  dsimp only at pc frame u9 u19 old
  subst pc
  refine ((lengthInputs site frame (object.inputs.frozen old) u9 u19).frozen keep).bind ?_
  rintro ⟨_, u, heap⟩ ⟨⟨pc, frame, fields⟩, more⟩
  dsimp only at pc frame fields more
  subst pc
  replace old := old.trans more
  refine ((lengthOutputs site frame fields (object.outputs.frozen old)).frozen keep).bind ?_
  rintro ⟨_, u, heap⟩ ⟨⟨pc, frame, u9, u18, u21, u23⟩, more⟩
  dsimp only at pc frame u9 u18 u21 u23 more
  subst pc
  replace old := old.trans more
  obtain ⟨_, start, begins, ends, room, _⟩ := object.inputs
  have count : (witnessStacks tx).length = tx.body.inputs.val.length := by
    rw [witnessStacks, List.length_map, List.length_range]
  refine lengthWitness (cell := cell) site frame ⟨u9, u18, rfl, u21, u23⟩
    (object.witness.frozen old) ?_ ?_ ?_
  · rw [ends, begins, count]
  · rw [begins, count]
    exact room
  · rw [count]

end BtcLean.Impl.ISA.RV64.Chain
