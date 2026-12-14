import BtcLean.Impl.ISA.X86.ExecuteNumberSuffix
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent

/-!
  # Positive numbers on x86-64 with witness checks enabled

  The selected witness and scriptSig are empty. The locking script is
  OP_1 through OP_16 followed by at most 201 OP_NOPs. Its bytes rule
  out both P2SH and a witness program. The ordinary execution loop
  can therefore use the engine returned by the witness-aware path.

  Checked claims:
  * NewEngine inspects the selected input's empty witness and returns
    the engine that Execute receives.
  * Execute returns nil through the final RET. Its acceptance agrees
    with scriptCheck at every suffix length, including 22 and 201.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs ra : Word} {respond : State → Option State} {f : Flags}

/-- The caller represents the selected witness as empty, passes
the same two template flags and supplies the runtime responses
for constructing the engine and executing the positive constant. -/
def NumberSuffixAbsentEntry (length : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (op : UInt8) (n : Nat) (flags : Script.Flags) : Prop :=
  Setup p live old m ∧ e.WitnessFields live 0 ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
  StackClearAt true live old ∧ ParserImage p live m old (r 14) ∧
  ParseInput p live m old (r 14) e.script e.cap [] ∧
  ParseInput p live m old (r 14) (r 0) (r 1) (op :: List.replicate length 97) ∧
  r 3 = word (length + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Loaded live old m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size) ∧
  Loaded live old m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size) ∧
  Transaction p live old (r 7) ∧ Images p live old m ∧ DispatchImages p live old m ∧
  Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
    (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size) ∧
  Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size) ∧
  (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n (invoke s ra)

open BtcLean.Script in
/-- With WITNESS and P2SH enabled, the constructor and Execute
accept an empty selected witness and scriptSig spending a positive
constant with up to 201 OP_NOPs. The linked result agrees with
scriptCheck for that selected coin and input. -/
theorem returns_numberSuffixAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : NumberSuffixAbsentEntry count p live respond m r f old fs ra e op n flags) :
    PositiveRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, low, high, canonical,
    runtime, apart, free, image, first, second, size, support, allocations, build, test, src,
    images, code, push, elem, deeper, drop, checks, link, calls⟩ := entry
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨ordinary, absent⟩ := Spend.noTemplates_numberSuffix count opcode hi
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_witnessAbsent (sig := []) env e observed (.inr nonzero) clean pushOnly minimal
      (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
      free image first second (by rw [length, size]) (by decide) (by omega) support allocations
      build test src
  have width : RV64.Parse.WidthOne (op :: List.replicate count 97) := by
    intro i hi
    cases i with
    | zero => exact RV64.Parse.WidthOne.constant (op := op) (.inr (by omega)) 0 (by simp)
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_replicate]
      decide +kernel
  have parsed : Parsing p live m old (r 14) (r 0) (op :: List.replicate count 97) :=
    ⟨second.access.toReadable, image.parser, image.next, image.guard, image.apart, image.room,
      second.outside, second.backing, image.pointer, image.records, image.hits, second.contents,
      image.tables, width⟩
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executeNumberSuffix limit constructed env images parsed code push support elem stack
      (fun a k alive gap => (free a k alive gap).clear)
      (fun x y z via => ⟨(apart x y z via).1.clear, (apart x y z via).2.clear⟩)
      drop checks deeper size lo hi opcode ra link (calls vm pair main alt s constructed)
  rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit lo hi opcode,
    on, empty]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
