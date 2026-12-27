import BtcLean.Impl.ISA.RV64.Chain.BtcdPrecise
import BtcLean.Impl.ISA.RV64.Chain.BtcdProgramInfo

/-!
  # btcd's count for a witness program behind a script hash on RV64

  Checked claims:
  * `leads_nestedCount`: the part of the function for a program behind a script hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {cap : Nat}
  {script key : List UInt8} {flags : Flags} {witness : WitnessStack}

/-- The function `GetWitnessSigOpCount` runs for a caller with the registers `u` and the memory
`start`. -/
structure WitnessCountState (G : Program) (S : Given) (u : Nat → Word) (start m : Memory) :
    Prop where
  /-- The jumps to other packages. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The tokenizer. -/
  tokens : Linked G.p BtcdSigOpsRV64.image m
  /-- The functions for scripts. -/
  code : Linked G.p BtcdScriptRV64.image m
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, 72)], 6 * G.fee, start⟩
    (u 2 + 18446744073709551560#64) (G.deep + 352)
    [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 72)]
    [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 72)] [] (6 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551560#64, 56)
  /-- The place for the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 72)
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551560#64) 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread

/-- The scripts and the witness are arguments of the function. -/
structure WitnessArgs (G : Program) (S : Given) (u : Nat → Word) (script key : List UInt8)
    (cap : Nat) (witness : WitnessStack) : Prop where
  /-- The length of the signature script. -/
  len : u 11 = BitVec.ofNat 64 script.length
  /-- The capacity of its slice. -/
  at12 : u 12 = BitVec.ofNat 64 cap
  /-- The signature script. -/
  text : Text G S (u 10) script
  /-- It is short. -/
  small : script.length < 2 ^ 31
  /-- The capacity is large enough. -/
  roomy : script.length ≤ cap
  /-- It is a positive number. -/
  big : cap < 2 ^ 63
  /-- The length of the script of the output. -/
  len' : u 14 = BitVec.ofNat 64 key.length
  /-- The script of the output. -/
  text' : Text G S (u 13) key
  /-- It is short. -/
  small' : key.length < 2 ^ 31
  /-- The number of witness items. -/
  count : u 17 = BitVec.ofNat 64 witness.val.length
  /-- It is a positive number or zero. -/
  few : witness.val.length < 2 ^ 63
  /-- The witness items. -/
  items : Rows G S 24 (fun a item => ItemAt G S a item.val) (u 16) witness.val
  /-- They are short. -/
  short : ∀ item ∈ witness.val, item.val.length < 2 ^ 31

/-- A payment that is neither to a witness program nor to a script hash counts zero. -/
theorem witness_plain (no : witnessProgram? key = none) (kind : isPayToScriptHash key = false)
    (items : List (List UInt8)) : countWitnessSigOps flags script key items = 0 := by
  rw [countWitnessSigOps, no]
  simp [kind]

/-- So does a signature script with other opcodes than pushes. -/
theorem witness_other (no : witnessProgram? key = none) (kind : isPayToScriptHash key = true)
    (push : isPushOnly script = false) (items : List (List UInt8)) :
    countWitnessSigOps flags script key items = 0 := by
  rw [isPushOnly_eq_isSome script []] at push
  rw [countWitnessSigOps, no]
  cases last : pushOnlyLastData script [] with
  | none => simp [kind]
  | some _ => simp [last] at push

/-- The last push decides about a payment to a script hash. -/
theorem witness_last {data : List UInt8} (on : flags.witness = true)
    (no : witnessProgram? key = none) (kind : isPayToScriptHash key = true)
    (last : pushOnlyLastData script [] = some data) (items : List (List UInt8)) :
    countWitnessSigOps flags script key items = match witnessProgram? data with
      | some (version, program) => witnessSigOps version program items
      | none => 0 := by
  rw [countWitnessSigOps, no]
  simp only [on, kind, last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option quotPrecheck false in
/-- A call of the function. -/
local notation "Done" => Returned G ⟨btcdRV64ScriptWitnessCountBase, u, start⟩
  [(u 2 + 8#64, 72)] (6 * G.fee) fun q _ =>
    q 10 = BitVec.ofNat 64 (countWitnessSigOps flags script key (witness.val.map (·.val)))

set_option maxRecDepth 65536 in
/-- The script of the output is not a witness program. -/
theorem leads_nestedCount (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (on : flags.witness = true) (given : WitnessArgs G S u script key cap witness)
    (state : WitnessCountState G S u start m) (no : witnessProgram? key = none)
    (top : r 2 = u 2 + 18446744073709551560#64) (thread' : r 27 = G.thread)
    (at8 : r 8 = u 8) (at10 : r 10 = u 10) (at11 : r 11 = u 11) (at12' : r 12 = u 12)
    (at13 : r 13 = u 13) (at14 : r 14 = BitVec.ofNat 64 key.length) (at16 : r 16 = u 16)
    (at17 : r 17 = BitVec.ofNat 64 witness.val.length) :
    Leads G.p G.lib ⟨0x2d16ca#64, r, m⟩ Done := by
  obtain ⟨len, at12, text, small, roomy, big, len', text', small', count, few, items, short⟩ :=
    given
  obtain ⟨jumps, tokens, code, now, frame, args, back, link, thread⟩ := state
  have still := now.world.still
  have skirts := now.skirts
  rw [len] at at11
  rw [at12] at at12'
  by_cases size : key.length = 23
  · obtain ⟨a, b, c, shown, own, first, second, last, test, ptr⟩ := hash_bytes text' size
    rw [size] at at14
    go_run
    cases kind : isPayToScriptHash key with
    | false =>
      rw [witness_plain no kind]
      rw [kind] at test
      refine leads_branch (fun one => ?_) fun _ => ?_
      · go_run
        refine leads_branch (fun two => ?_) fun _ => ?_
        · go_run
          rw [ite_eq_right fun three => Bool.false_ne_true (test.mpr ⟨one, two, three⟩)]
          go_run
          go_return
        · go_run
          go_return
      · go_run
        go_return
    | true =>
      obtain ⟨one, two, three⟩ := test.mp kind
      rw [ite_eq_left one]
      go_run
      rw [ite_eq_left two]
      go_run
      rw [ite_eq_left three]
      go_run
      rw [ite_eq_right ptr]
      go_run
      go_call leads_pushOnly (cap := cap) rt lib table with q heap pushed
      go_run
      cases push : isPushOnly script with
      | false =>
        rw [ite_eq_left (by rfl), witness_other no kind push]
        go_run
        go_return
      | true =>
        rw [ite_eq_right (by decide)]
        go_run
        by_cases any : script = []
        · subst any
          rw [ite_eq_left (by rfl), witness_last on no kind (data := []) (by
            rw [pushOnlyLastData])]
          go_run
          go_return
          rfl
        rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr any))]
        go_run
        go_call leads_lastPush (cap := cap) rt lib table with q heap ⟨data, found, slice⟩
        obtain ⟨len'', -, -⟩ := id slice
        rw [witness_last on no kind found]
        have less := slice.short
        go_run
        by_cases none : data = []
        · subst none
          rw [ite_eq_left (by rfl)]
          go_run
          go_return
          rfl
        rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr none))]
        have text'' := slice.text text none
        go_run
        by_cases fits : 4 ≤ data.length ∧ data.length ≤ 42
        · rw [ite_eq_right ((size_test (by omega)).not.mpr (not_not_intro fits))]
          obtain ⟨a, b, shown, own, first, second, test⟩ := program_bytes text'' fits.1 fits.2
          go_run
          cases is : witnessProgram? data with
          | none =>
            rw [is] at test
            replace test := test.not.mp Bool.false_ne_true
            refine leads_branch (fun zero => ?_) fun zero => ?_
            · go_run
              rw [ite_eq_right fun same => test ⟨.inl zero, same⟩]
              go_run
              go_return
            · go_run
              refine leads_branch (fun _ => ?_) fun low => ?_
              · go_run
                go_return
              · go_run
                rw [ite_eq_right fun same => test ⟨.inr low, same⟩]
                go_run
                go_return
          | some pair =>
            obtain ⟨version, program⟩ := pair
            rw [is] at test
            obtain ⟨number, same⟩ := test.mp rfl
            have finish (x : Nat → Word) (top : x 2 = u 2 + 18446744073709551560#64)
                (thread' : x 27 = G.thread) (at10 : x 10 = q 10)
                (at11 : x 11 = BitVec.ofNat 64 data.length) :
                Leads G.p G.lib ⟨0x2d1774#64, x, heap⟩ (Returned G
                  ⟨btcdRV64ScriptWitnessCountBase, u, start⟩ [(u 2 + 8#64, 72)] (6 * G.fee)
                  fun q _ => q 10 = BitVec.ofNat 64
                    (witnessSigOps version program (witness.val.map (·.val)))) := by
              go_run
              go_call leads_programCount (script := data) rt lib table with q' heap' counted
              go_run
              go_return
            refine leads_branch (fun zero => ?_) fun zero => ?_
            · go_run
              rw [ite_eq_left same]
              exact finish _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
            · go_run
              rw [ite_eq_right (number.resolve_left zero)]
              go_run
              rw [ite_eq_left same]
              exact finish _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        · rw [ite_eq_left ((size_test (by omega)).mpr fits), program_size fits]
          go_run
          go_return
  · rw [witness_plain no (hash_size size)]
    go_run
    rw [ite_eq_right (length_off (k := 23) (by decide) (by omega) (by omega) size)]
    go_run
    go_return

end BtcLean.Impl.ISA.RV64.Chain
