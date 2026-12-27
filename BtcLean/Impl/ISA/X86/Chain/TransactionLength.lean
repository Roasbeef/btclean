import BtcLean.Impl.ISA.RV64.Chain.TransactionLength
import BtcLean.Impl.ISA.X86.Chain.TxLength.Inputs
import BtcLean.Impl.ISA.X86.Chain.TxLength.Outputs
import BtcLean.Impl.ISA.X86.Chain.TxLength.Witness

/-!
  # The serialized size of a transaction in Core on x86-64

  `SerializeTransaction` adds the sizes of the version, the inputs, the
  outputs and the lock time to a counter. If the caller asks for witnesses and
  the transaction has some, it also adds the marker, the flag and the stacks.

  Checked claims:
  * `leads_transactionLength`: the counter grows by the length of the
    specified encoding, with or without witnesses.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt OutputAt StackAt TxAt Rows VectorAt Given inputsSize
  outputsSize prefixSize stacksSize wantedSize wantedSize_eq add_sub_cancel_word count_rows
  some_rows witnessStacks)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {counter fs a w : Word} {m heap : Memory}
  {r u v : Nat → Word} {f g : Flags} {flag : Word}

namespace TxLength

/-- The function has returned with the size `w` in the counter. -/
abbrev Measured (counter fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (w : Word) :
    State → Prop :=
  Returned saved ⟨coreAMD64TransactionLengthBase, r, f, m, fs⟩
    [(counter, 8), (r 4 - 136#64, 136)] fun _ heap => readLE heap counter 8 = w

set_option maxRecDepth 65536 in
/-- The lock time and the return. -/
theorem lengthEnd (host : Host p lib fs) (site : Site p counter r m)
    (frame : Measuring p counter fs r m w u heap) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 525#64, u, g, heap, fs⟩
      (Measured counter fs r f m (w + 4#64)) := by
  obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  obtain ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .transactionLength
  x_run code'
  x_run code'
  x_return
  rw [read_eight]

set_option maxRecDepth 65536 in
/-- The witness stacks if the flag is set. -/
theorem lengthWitness (host : Host p lib fs) (site : Site p counter r m)
    {xs : List (List (List UInt8))} (frame : Measuring p counter fs r m w u heap)
    (rows : Rows (user p) (StackAt (user p)) 104 (a + 80#64) xs heap)
    (room : a.toNat + 104 * xs.length < 2 ^ 63) (u12 : u 12 = flag)
    (small : flag = 0#64 ∨ flag = 1#64) (u13 : u 13 = a)
    (u14 : u 14 = a + BitVec.ofNat 64 (104 * xs.length))
    (number : readLE heap (r 4 - 80#64) 8 = BitVec.ofNat 64 xs.length) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 362#64, u, g, heap, fs⟩
      (Measured counter fs r f m
        (w + BitVec.ofNat 64 (if flag = 0#64 then 0 else stacksSize xs) + 4#64)) := by
  have ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  have ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  have code' := code .transactionLength
  have test : flag.setWidth 8 = 0#8 ↔ flag = 0#64 := by rcases small with rfl | rfl <;> decide
  x_run code' 525
  simp only [test]
  refine leads_branch (fun off => ?_) fun on => ?_
  · rw [ite_eq_left off, BitVec.add_zero]
    refine lengthEnd host site ?_
    constructor <;> x_fact
  rw [ite_eq_right on]
  x_run code' 525
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    rw [show stacksSize [] = 0 from rfl, BitVec.add_zero]
    refine lengthEnd host site ?_
    constructor <;> x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    x_run code' 400
    refine from_there (stackLoop (i := 0) (a := a + 80#64) (w := w) host site (by omega)
      (Nat.zero_add _) ?_ ⟨?_, ?_, ?_⟩ rows) fun v g out frame => lengthEnd host site frame
    · constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The outputs. -/
theorem lengthOutputs (host : Host p lib fs) (site : Site p counter r m) {xs : List TxOut}
    (frame : Measuring p counter fs r m w u heap) (keeps : Keeps [5, 12, 13, 14, 15] u v)
    (vector : VectorAt (user p) (OutputAt (user p)) 40 (v 5 + 24#64) xs heap)
    (number : readLE heap (r 4 - 80#64) 8 = a) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 211#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 362#64) fs fun u heap =>
        Measuring p counter fs r m
          (w + BitVec.ofNat 64 (prefixSize xs.length + outputsSize xs)) u heap ∧
        Keeps [5, 12, 13, 14, 15] u v ∧ readLE heap (r 4 - 80#64) 8 = a) := by
  have ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  have ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have u5 : u 5 = v 5 := keeps 5 (by decide)
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := vector
  change Shown (reads p) 8 (v 5 + 24#64, 24) at shown
  have code' := code .transactionLength
  x_run code' 362
  simp only [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := xs.length) (by decide) (by omega)]
  have stream' : readLE heap (r 6 + 8#64) 8 = counter := by x_fact
  x_call leads_prefixSize host code with q heap changes added
  rw [toNat_small (by omega)] at added
  x_run code' 316 362
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    x_run code' 362
    refine reached ⟨?_, ?_, ?_⟩
    · rw [show outputsSize [] = 0 from rfl, Nat.add_zero]
      constructor <;> x_fact
    all_goals x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine outputLoop (b := start) site keep ?_ ?_ rows room ?_ ?_ rfl ?_
    · constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The inputs. The transaction is at `a`. -/
theorem lengthInputs (host : Host p lib fs) (site : Site p counter r m) {xs : List TxIn}
    (frame : Measuring p counter fs r m w u heap)
    (vector : VectorAt (user p) (InputAt (user p)) 104 a xs heap) (u5 : u 5 = a)
    (u12 : u 12 = flag) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 62#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 211#64) fs fun u out =>
        Measuring p counter fs r m
          (w + BitVec.ofNat 64 (prefixSize xs.length + inputsSize xs)) u out ∧
        (u 5 = a ∧ u 12 = flag ∧ u 13 = readLE heap a 8 ∧ u 14 = readLE heap (a + 8#64) 8) ∧
        readLE out (r 4 - 80#64) 8 = BitVec.ofNat 64 xs.length) := by
  have ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  have ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := vector
  change Shown (reads p) 8 (a, 24) at shown
  rw [begins, ends]
  have code' := code .transactionLength
  have count : (start + BitVec.ofNat 64 (104 * xs.length) - start).sshiftRight 3 *
      5675921253449092805#64 = BitVec.ofNat 64 xs.length := by
    rw [add_sub_cancel_word]
    exact count_rows (k := 13) (i := 5675921253449092805) (by decide) (by omega)
  x_run code' 211
  simp only [count] at *
  have stream' : readLE heap (r 6 + 8#64) 8 = counter := by x_fact
  x_call leads_prefixSize host code with q heap changes added
  rw [toNat_small (by omega)] at added
  x_run code' 151 211
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    refine reached ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [show inputsSize [] = 0 from rfl, Nat.add_zero]
      constructor <;> x_fact
    all_goals x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    x_run code' 151
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine from_there (inputLoop (a := BitVec.ofNat 64 (x :: xs).length) (b := start) (v := q)
      (w := w + BitVec.ofNat 64 (prefixSize (x :: xs).length))
      (w' := w + BitVec.ofNat 64 (prefixSize (x :: xs).length)) site ?_ ?_ rows room ?_ ?_ ?_ rfl
      ?_) ?_
    · constructor <;> x_fact
    case refine_7 =>
      rintro v g out ⟨frame, keeps, number⟩
      refine reached ⟨frame, ⟨?_, ?_, ?_, ?_⟩, number⟩ <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The marker and the flag. -/
theorem lengthMarker (host : Host p lib fs) (site : Site p counter r m)
    (frame : Measuring p counter fs r m w u heap) (u5 : u 5 = a) (u6 : u 6 = r 6) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 609#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 62#64) fs fun u heap =>
        Measuring p counter fs r m (w + 2#64) u heap ∧ u 5 = a ∧ u 12 = 1#64) := by
  have ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  have ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .transactionLength
  x_run code' 62
  have stream' : readLE heap (r 6 + 8#64) 8 = counter := by x_fact
  x_call leads_prefixSize host code with q heap changes added
  rw [show prefixSize (0#64).toNat = 1 from rfl] at added
  x_run code' 62
  refine reached ⟨?_, ?_, ?_⟩
  · constructor <;> x_fact
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The version, the marker and the flag. -/
theorem lengthStart {tx : Tx} {allow : Bool} (host : Host p lib fs) (site : Site p counter r m)
    (code : Linked p CoreBlockAMD64.image m) (object : Given (user p) 8 (r 7, 128))
    (segwit : readLE m (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
    (choice : (r 2).setWidth 8 = if allow then 1#8 else 0#8) :
    Leads p lib ⟨coreAMD64TransactionLengthBase, r, f, m, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 62#64) fs fun u heap =>
        Measuring p counter fs r m
          (readLE m counter 8 + BitVec.ofNat 64 (if allow && tx.isSegWit then 6 else 4)) u heap ∧
        u 5 = r 7 ∧ u 12 = (if allow && tx.isSegWit then 1#64 else 0#64)) := by
  have ⟨link, forward, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  obtain ⟨shown, fixed⟩ := object
  change Shown (reads p) 8 (r 7, 128) at shown
  change Fixed (writes p) (r 7, 128) at fixed
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .transactionLength
  x_run code' 62
  rw [choice]
  cases allow with
  | false =>
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine reached ⟨?_, ?_, ?_⟩
    · constructor <;> x_fact
      rfl
    all_goals x_fact
    rfl
  | true =>
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    x_run code' 62 609
    cases tx.isSegWit with
    | false =>
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      refine reached ⟨?_, ?_, ?_⟩
      · constructor <;> x_fact
        rfl
      all_goals x_fact
      rfl
    | true =>
      refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
      rw [show BitVec.ofNat 64 (if (true && true) = true then 6 else 4) = 4#64 + 2#64 from rfl,
        ← BitVec.add_assoc]
      refine lengthMarker host site ?_ ?_ ?_
      · constructor <;> x_fact
      all_goals x_fact

end TxLength

open TxLength

/-- `SerializeTransaction` on a counting stream adds the size of the transaction at RDI. DL tells
whether the caller wants the witnesses. -/
theorem leads_transactionLength {tx : Tx} {allow : Bool} (host : Host p lib fs)
    (code : Linked p CoreBlockAMD64.image m) (site : Site p counter r m)
    (object : TxAt (user p) (r 7) tx m) (choice : (r 2).setWidth 8 = if allow then 1#8 else 0#8) :
    Leads p lib ⟨coreAMD64TransactionLengthBase, r, f, m, fs⟩
      (Measured counter fs r f m
        (readLE m counter 8 + BitVec.ofNat 64 (wantedSize allow tx))) := by
  rw [← wantedSize_eq]
  refine ((lengthStart host site code object.object object.segwit choice).frozen host.keep).bind ?_
  rintro ⟨_, u, g, heap, _⟩ ⟨⟨pc, tls, frame, u5, u12⟩, old⟩
  dsimp only at pc tls frame u5 u12 old
  subst pc tls
  have first := object.object.first old 8 (by decide)
  have last := object.object.field old 8 8 (by decide)
  refine ((lengthInputs host site frame (object.inputs.frozen old) u5 u12).frozen host.keep).bind ?_
  rintro ⟨_, u, g, heap, _⟩ ⟨⟨pc, tls, frame, ⟨u5, u12, u13, u14⟩, number⟩, more⟩
  dsimp only at pc tls frame u5 u12 u13 u14 number more
  subst pc tls
  rw [first] at u13
  rw [last] at u14
  replace old := old.trans more
  refine ((lengthOutputs host site frame (fun _ _ => rfl) (u5 ▸ object.outputs.frozen old)
    number).frozen host.keep).bind ?_
  rintro ⟨_, v, g, heap, _⟩ ⟨⟨pc, tls, frame, keeps, number⟩, more⟩
  dsimp only at pc tls frame keeps number more
  subst pc tls
  replace old := old.trans more
  obtain ⟨_, start, begins, ends, room, _⟩ := object.inputs
  have count : (witnessStacks tx).length = tx.body.inputs.val.length := by
    rw [witnessStacks, List.length_map, List.length_range]
  rw [← count] at number ends room
  refine lengthWitness host site frame (object.witness.frozen old) (begins ▸ room)
    ((keeps 12 (by decide)).trans u12) ?_ ((keeps 13 (by decide)).trans u13) ?_ number
  · cases allow <;> cases tx.isSegWit <;> simp
  · rw [keeps 14 (by decide), u14, ends, begins]

end BtcLean.Impl.ISA.X86.Chain
