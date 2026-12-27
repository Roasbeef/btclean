import BtcLean.Impl.ISA.RV64.EngineLongCalled
import BtcLean.Impl.ISA.RV64.EngineNestedCalled
import BtcLean.Impl.ISA.RV64.EngineProgramCaller
import BtcLean.Impl.ISA.RV64.LoopNativeInput
import BtcLean.Impl.ISA.RV64.LoopNestedInput

/-!
  # P2WPKH and P2WSH spends from NewEngine to the verdict on RV64

  NewEngine returned an engine with a version-zero witness program. The program comes from
  the output script, or from the redeem script of a P2SH spend. The caller then calls Execute.

  Checked claims:
  * Execute returns nil if and only if the Script rule accepts the spend. The witness is
    arbitrary. If it has more than 1,001 items, then the runtime must be able to move the table of
    the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room space i count need fee spare depth cost inner e sum deep big : Nat} {m : Memory}
  {r : Nat → Word} {old ra vm pair main alt wit c x : Word} {sig pk redeem program : List UInt8}
  {lib : Library} {flags : Script.Flags} {ctx : SpendContext} {s : State} {items : List Item}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The heap for a spend with a version-zero witness program. The number `big` bounds the heap
for a copy of a stack. -/
def witnessBudget (H : GoHeap) (fee big : Nat) : Nat :=
  20522 * fee + WitnessKeyHash.payCost H + 2 * H.charge 96 + 13 * H.charge 24 + 2 * big

/-- The heap `more` for a long witness is zero if the witness is short. -/
private theorem spared {P : Nat → Nat → Prop} {size budget : Nat} (rich : budget ≤ spare)
    (long : 1001 < size → ∃ d rate, P d rate ∧ budget + longBudget fee rate size ≤ spare) :
    ∃ more, budget + more ≤ spare ∧
      (1001 < size → ∃ d rate, P d rate ∧ longBudget fee rate size ≤ more) := by
  by_cases many : 1001 < size
  · obtain ⟨d, rate, held, le⟩ := long many
    exact ⟨_, le, fun _ => ⟨d, rate, held, le_rfl⟩⟩
  · exact ⟨0, rich, fun no => absurd no many⟩

namespace EngineCaller

/-- The engine and the memory hold the program and the witness of the input. The program is
the rest of the script `k` after `d` bytes. -/
theorem program_input {hash : Bool} {g : Fin 4 → Word}
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : ProgramCaller p lib H V E I m r ctx i wit items space e sum inner need deep big)
    (ret : Rested hash g I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) {k d : Nat}
    (lt : k < 2) (later : 0 < d) (some' : 0 < program.length)
    (part : (given sig pk at_.script at_.cap r k).1.drop d = program)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    WitnessHeld p vm i ((given sig pk at_.script at_.cap r k).2.1 + word d) program wit items space
      (taken vm pair K) s.mem := by
  obtain ⟨tx, lined, index, slice⟩ := h.witness_slice A ret arrival wide
  obtain ⟨span, text⟩ := (h.listed ret arrival k lt (taken_covers wide)).code
  have short := (h.given_good k).1
  have length := congrArg List.length part
  rw [List.length_drop] at length
  refine ⟨tx, lined, index, slice, A.witness.kept fun x mem =>
    ⟨.inl (wide x mem), ret.same x mem⟩, A.few,
    ⟨?_, fun j lt => ?_⟩, fun nil => ?_, by omega⟩
  · rw [← length]
    exact span.field d _ (by omega)
  · rw [word, word, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (text (d + j) (by omega)).trans ?_
    simp [← part]
  · have low := span.1
    have := congrArg BitVec.toNat nil
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    change _ = 0 at this
    omega

/-- Execute agrees with the full Script check on every engine with a native version-zero
witness program. This covers P2WPKH and P2WSH outputs. The engine can point to any valid hashes. -/
theorem runs_native
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (long : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (present : x ≠ 0) (hashes : CachedHashes (Seen p K) s.mem x tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (0, program))
    (active : flags.witness = true)
    (ret : Rested false (words (word 0) (r 10 + 2) (word program.length) (r 12 + -2)) I vm pair
      main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y)
    (enough : 10000 * fee + spare ≤ H.room s.mem) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨more, rich, long⟩ := spared (P := fun d rate => LongSupplies p lib H need d rate
    items.length) rich long
  obtain ⟨shape, low, -⟩ := program_shape found
  have input := h.program_input A ret arrival (k := 1) (d := 2) (program := program) (by decide)
    (by decide) (by omega) (by change pk.drop 2 = program; rw [shape]; rfl) wide
  have list := arrival.list.read
  exact ((h.needs (grow := 0) (sign := 0) G ret arrival wide).native_accepts
    (A.program_needs present hashes ret arrival wide)
    ⟨h.called ret arrival (by rw [none']; rfl) stack
        (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
        (.inr (program_bare found)) wide, ⟨rfl, rfl, none'⟩, ⟨rfl, rfl⟩,
      ⟨input, ⟨ret.fields.program 1, ret.fields.program 2, ret.fields.program 0⟩,
        (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
          ret.fields.list.1.2.2,
        ⟨ret.lined.2.1, list.1⟩,
        ⟨list.1, fun k lt => ⟨list.2 k lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩,
        .inl ⟨rfl, rfl⟩, fun _ mem => absurd mem List.not_mem_nil⟩, h.area.2, by
      change 10000 * fee + 3 * H.charge 24 + (3 * H.charge 24 + (WitnessKeyHash.payCost H + fee +
        H.charge 96 + H.charge 24 + big + H.charge 24)) + more ≤ spare
      unfold witnessBudget at rich
      omega⟩
    (fun many => by
      obtain ⟨d, rate, L, le⟩ := long many
      exact ⟨d, rate, A.long_call L ret arrival wide, le⟩)
    ordered selected spent left right A.same found active).mono fun _ done =>
      h.judged ⟨rfl, rfl⟩ done

/-- The same if NewEngine got the hashes from its caller. -/
theorem judges_native
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (long : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (present : r 17 ≠ 0)
    (hashes : CachedHashes (Seen p I) m (r 17) tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (0, program))
    (active : flags.witness = true)
    (ret : Built false (words (word 0) (r 10 + 2) (word program.length) (r 12 + -2)) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := h.later _ _ _ _ _ _ _ ret
  exact h.runs_native G A long present (hashes.now (fun x seen => ⟨seen.1, seen.2⟩) fun x seen =>
    (h.rested ret).same x seen.2) stack rich ordered selected spent left right none' found active
    (h.rested ret) arrival (fun _ => id) enough

/-- Execute agrees with the full Script check on every engine with a version-zero witness
program inside P2SH. The engine can point to any valid hashes. -/
theorem runs_nested
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (long : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (present : x ≠ 0) (hashes : CachedHashes (Seen p K) s.mem x tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program))
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (ret : Rested true (words (word 0) (at_.script + 3) (word program.length) c) I vm pair
      main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y)
    (enough : 10000 * fee + spare ≤ H.room s.mem) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨more, rich, long⟩ := spared (P := fun d rate => LongSupplies p lib H need d rate
    items.length) rich long
  obtain ⟨shape, low, -⟩ := program_shape found
  have whole := (FinalToken.nested_shape found).2.1
  have input := h.program_input A ret arrival (k := 0) (d := 3) (program := program) (by decide)
    (by decide) (by omega) (by change sig.drop 3 = program; rw [only, whole, shape]; rfl) wide
  have filled : sig ≠ [] := by
    rw [only, whole]
    exact List.cons_ne_nil _ _
  have list := arrival.list.read
  exact ((h.needs (grow := 0) (sign := 0) G ret arrival wide).nested_accepts
    (A.program_needs present hashes ret arrival wide)
    ⟨h.called (k := 0) ret arrival (ite_eq_right filled).symm stack
        (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
        (.inr (nested_bare only found)) wide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨input, ⟨ret.fields.program 1, ret.fields.program 2, ret.fields.program 0⟩⟩,
      (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
        ret.fields.list.1.2.2,
      ⟨list.1, fun k lt => ⟨list.2 k lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩,
      h.area.2, by
      have := Nat.mul_le_mul_right fee h.short.2
      change pk.length * fee + (520 * fee + (10000 * fee + 3 * H.charge 24 + (3 * H.charge 24 +
        (WitnessKeyHash.payCost H + fee + H.charge 96 + H.charge 24 + big + H.charge 24)) + more) +
          (H.charge 24 + (H.charge 24 + H.charge 24) + fee + H.charge 96 + H.charge 24)) +
            H.charge 24 + big ≤ spare
      unfold witnessBudget at rich
      omega⟩
    (fun many => by
      obtain ⟨d, rate, L, le⟩ := long many
      exact ⟨d, rate, A.long_call L ret arrival wide, le⟩)
    ordered selected spent left right A.same only lock found p2sh active).mono fun _ done =>
      h.judged ⟨rfl, rfl⟩ done

/-- The same if NewEngine got the hashes from its caller. -/
theorem judges_nested
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (long : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (present : r 17 ≠ 0)
    (hashes : CachedHashes (Seen p I) m (r 17) tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program))
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (ret : Built true (words (word 0) (at_.script + 3) (word program.length) c) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := h.later _ _ _ _ _ _ _ ret
  exact h.runs_nested G A long present (hashes.now (fun x seen => ⟨seen.1, seen.2⟩) fun x seen =>
    (h.rested ret).same x seen.2) stack rich ordered selected spent left right only lock found p2sh
    active (h.rested ret) arrival (fun _ => id) enough

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
