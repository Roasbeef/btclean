import BtcLean.Impl.ISA.RV64.ScriptHashKeyHashAgree
import BtcLean.Impl.ISA.RV64.SpendWorld
import BtcLean.Impl.ISA.Spend.OneInput

/-!
  # The assumptions of the P2SH theorems hold together on RV64

  The theorems about P2SH in btcd assume much about the code, the memory, the
  stack, the Go runtime and the cryptographic library. If two assumptions
  contradicted each other, the theorems would say nothing. Here is one concrete
  state for each unlocking script, each hash and all flags with P2SH and
  without the witness rule. It meets all assumptions at once.

  Checked claims:
  * The concrete state meets the assumptions about NewEngine and Execute.
  * So the binary, started in this state, answers as the Script rule. No
    assumption about the state or the runtime is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (HashEntry checkArea redeemCall redeemCost keyHashCost)

set_option maxRecDepth 32768

variable {unlocking locking digest inner : List UInt8} {wit : Wit} {flags : Script.Flags}
  {t : Word × Array (BitVec 8)} {sig key redeem : Script.Token} {prior : List Script.Token}

/-- The image of the double hash in this memory. -/
noncomputable def hashes (unlocking locking : List UInt8) (wit : Wit) : Service :=
  Digest.linked arena.strict (Pinned.lookup
    (code ++ data ++ (btcdRV64OpcodesBase, opcodeBytes) :: spend unlocking locking wit)
    (arena.settle (fun _ => 0) 0)) 0x1000 32

/-- A cryptographic package that needs no stack, no heap and no image. -/
def silent : Service where
  depth := 0
  fee := 0
  image _ := False
  bytes _ := 0

/-- The registers at the entry of NewEngine. The return address is that of the
caller in the binary. -/
def regs (locking : List UInt8) (flags : Script.Flags) (j : Nat) : Word :=
  if j = 1 then 0x10000 else if j = 2 then old + 200 else if j = 10 then 0x40020000
  else if j = 11 ∨ j = 12 then word locking.length else if j = 13 then tx
  else if j = 15 then (Spend.btcdFlagWord flags).zeroExtend 64
  else if j = 27 then thread else 0

/-- Check a list entry by entry. -/
macro (name := pickImages) "pick_images" : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by pick_image, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

private theorem code_sub : ∀ t ∈ OpCheckSig.codes, t ∈ Digest.codeParts ++ code := by
  simp only [OpCheckSig.codes, OpCheckSig.texts, BaseVerify.texts, Removal.texts, Push.texts,
    Deletion.texts, Legacy.texts, Separators.texts, Clone.texts, SigParse.texts,
    List.cons_append, List.nil_append]
  pick_images

private theorem data_sub : ∀ t ∈ OpCheckSig.datas, t ∈ Digest.constantParts ++ data := by
  simp only [OpCheckSig.datas, SigParse.data, Legacy.types, Clone.types,
    List.cons_append, List.nil_append]
  pick_images

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The images of OP_CHECKSIG. -/
theorem images : OpCheckSig.Images access arena.strict Input old (hashes unlocking locking wit)
    silent silent (checkArea old 0x10000) thread (mem unlocking locking wit) where
  services s at_ x here := by
    rcases List.mem_cons.mp at_ with rfl | rest
    · refine ⟨Input.far ?_, by rw [mem_pinned]; rfl⟩
      rcases here with pinned | cell
      · obtain ⟨t, at_, hit⟩ := List.any_eq_true.mp pinned
        have span := piece_input (wit := wit) one two
          (List.mem_append_left _ (List.mem_append_left _ at_))
        have hit := of_decide_eq_true hit
        have := span.2 (x.toNat - t.1.toNat) (by omega)
        rwa [show t.1 + BitVec.ofNat 64 (x.toNat - t.1.toNat) = x from BitVec.eq_of_toNat_eq (by
          rw [Pinned.place (n := t.2.size) span.1 (by omega)]; omega)] at this
      · have span : Span Input btcdRV64BinarySerializer 8 := Low.input (by decide)
        have := span.2 _ cell
        rwa [show btcdRV64BinarySerializer + BitVec.ofNat 64 _ = x from
          ScriptHash.inner_at x] at this
    · rcases List.mem_cons.mp rest with rfl | rest
      · exact here.elim
      · obtain rfl := List.mem_singleton.mp rest
        exact here.elim
  data t at_ := have h := data_loaded one two (data_sub t at_); ⟨far_span h.2.2.1, h.1⟩
  code t at_ := code_loaded one two (code_sub t at_)
  slot := far_span (Low.input (by decide))
  records := far_span (Low.input (by decide))
  hits := far_span (Low.input (by decide))
  scalar := by
    have h := data_loaded (wit := wit) one two (t := (Execute.vectorFlag, #[0])) (by pick_image)
    exact ⟨by simpa using (h.2.2.1.2 0 Nat.one_pos).far, by simpa using h.1 0 Nat.one_pos⟩
  barrier := ⟨far_span (Low.input (by decide)), barrier_off one two⟩
  guard := ⟨far_span (high_input (by decide) (by decide)), by decide⟩
  bound := by rw [guard_zero one two]; decide
  mark := by nofun

/-- The sizes of the transaction. -/
theorem sized : Spend.TxRead.Sized (mem unlocking locking wit) tx where
  full := full one two
  short := by
    have size := Spend.spend_length (inputs_list (wit := wit) one two)
      (outputs_list one two)
    rw [input_script one two, output_script one two] at size
    omega

end

/-- The stack area of OP_CHECKSIG. -/
theorem depths : OpCheckSig.Depths access arena.strict (hashes unlocking locking wit) silent silent
    (checkArea old 0x10000) where
  held := {
    deep := by decide
    write := writable (by decide) (by decide)
    read := readable (by decide)
    records := fun x mine => by
      have := record_cells mine
      have := x.isLt
      change 0x10000 - 1232 + 1104 ≤ (x - (_ - word (0x10000 - 1232))).toNat
      rw [BitVec.toNat_sub, show ((checkArea old 0x10000).sp - word (0x10000 - 1232)).toNat =
        0x200effa0 by decide]
      omega }
  deep := by change 424 + (0x1000 + 624) + 0 ≤ 0x10000 - 1232 ∧ 0 ≤ 0x10000 - 1232; decide
  hash := by change 296 ≤ 0x1000 + 624; decide
  top := le_rfl

/-- One library meets the contracts of the runtime. -/
theorem services : ScriptHash.Services access (Responds respond) arena.strict
    (hashes unlocking locking wit) silent silent 0x1000 64 0x1000 32 0x1000 ∧
      Concats access (Responds respond) arena.strict := by
  rw [responds]
  exact Runtime.services usable (by decide) performs (Digest.linked_covers fun t mem =>
    (code_linked (unlocking := []) (locking := []) (wit := .none) (by decide) (by decide)
      (List.mem_append_left _ mem)).1) le_rfl
    (SigCache.checks_nil (fun _ _ _ h => h) Runtime.verifies)

/-- One signature check takes at most 64 KiB from the heap. -/
theorem check_budget {c : OpCheckSig.Call} {script item : List UInt8} {heap : Memory}
    (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (left : item.length ≤ 520) (right : script.length ≤ 526)
    (same : Spend.TxRead.body heap (c.vm + 8) = Spend.TxRead.body (mem unlocking locking wit) tx) :
    OpCheckSig.checkCost arena.strict (hashes unlocking locking wit) silent silent
      (checkArea old 0x10000) c script item heap + arena.strict.charge 1 ≤ 0x10000 := by
  have ins : Spend.TxRead.count heap (c.vm + 8 + 8) = 1 := by
    have := congrArg (fun b => b.inputs.val.length) same
    have eq := count_ins (wit := wit) one two
    simp only [Spend.TxRead.body, Spend.TxRead.table_length] at this
    exact this.trans eq
  have outs : Spend.TxRead.count heap (c.vm + 8 + 32) = 1 := by
    have := congrArg (fun b => b.outputs.val.length) same
    have eq := count_outs (wit := wit) one two
    simp only [Spend.TxRead.body, Spend.TxRead.table_length] at this
    exact this.trans eq
  have push := Script.pushEncoding_length_le left
  have rest := Script.findAndDelete_length_le script (Script.pushEncoding item)
  have charge (n : Nat) : arena.strict.charge n = 8 * ((n + 7) / 8) := rfl
  simp only [OpCheckSig.checkCost, SigParse.parseCost, BaseVerify.callCost, Removal.callCost,
    Legacy.callCost, Clone.cost, OpCheckSig.Call.verify, ins, outs, charge, hashes,
    Digest.linked, silent]
  omega

/-- A P2SH output has 23 bytes. -/
theorem lock_short (size : digest.length = 20) :
    (Spend.payToScriptHashScript digest).length ≤ 10000 := by
  simp [Spend.payToScriptHashScript, size]

/-- The concrete state meets all assumptions about NewEngine and Execute. -/
theorem entry {tokens : List Script.Token} {need : Nat} {other : Tx} {coins : List TxOut}
    (size : digest.length = 20) (rules : flags.p2sh = true ∧ flags.witness = false)
    (one : unlocking.length ≤ 10000)
    (seq : Spend.PushSequence unlocking (tokens ++ [redeem])) (member : sig ∈ tokens)
    (body : other.body =
      Spend.TxRead.body (mem unlocking (Spend.payToScriptHashScript digest) .none) tx)
    (room : need ≤ 0x7f0000) :
    HashEntry access Live Input respond arena.strict
      (hashes unlocking (Spend.payToScriptHashScript digest) .none) silent silent
      0x10000 0x1000 64 0x1000 32 0x1000 0x10000
      (mem unlocking (Spend.payToScriptHashScript digest) .none)
      (regs (Spend.payToScriptHashScript digest) flags) old 0x10000
      (arguments one (lock_short size))
      digest flags ⟨coins, 0, other⟩ need sig redeem := by
  have two := lock_short size
  have start := started (wit := .none) one two
  obtain ⟨ours, theirs⟩ := script_spans one two
  have span : Span Input tx 64 := high_input (by decide) (by decide)
  have source : Transaction access Live old tx :=
    ⟨readable (by decide), by decide, span.mono fun _ => .inl,
      off_frame span (by decide) (by decide)⟩
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    rules := rules
    cache := .none silent.bare rfl
    size := rfl
    hash := size
    unlockAt := parse_input one two ours (fun _ => unlocking_byte one two) one seq.parses
    lockAt := parse_input one two theirs (fun _ => locking_byte one two) two
      (Spend.scriptHash_parses size)
    short := one
    setup := setup one two
    parser := parser one two
    scanner := ⟨code_live one two (by pick_image), fun op => by
      simpa using width_access op (off := 0) (k := 1) (by decide) (by decide) (by decide)⟩
    stack := stack one two
    free := free
    source := source
    objects := objects start
    engine := fun vm t via => arena_clear (engine_within start via).1
    array := fun vm pair t via => arena_clear (pair_within start via).2.1
    allocations := allocations start
    inputs := fun x input => ⟨.inl input, input.off (by decide) (by decide)⟩
    scripts := ⟨ours, theirs⟩
    spans := spans one two
    aligned := aligned one two
    sized := sized one two
    body := body.symm
    tools := tools one two
    handlers := handlers one two
    images := images one two
    depths := depths
    deep := by decide
    opcodes := ⟨Low.input (by decide), Low.input (by decide), Low.input (by decide),
      tables_live one two, fun _ _ => lookup ours.1 _⟩
    table := fun op => width_access op (off := 24) (k := 8) (by decide) (by decide) (by decide)
    services := services.1
    later := fun vm pair main alt s ret => by
      obtain ⟨_, allocated, -, last, ok, -⟩ := ret
      obtain ⟨ready, left⟩ := world one two seq.parses allocated last ok
      exact ⟨ready, room.trans left, fun arr data cap heap slices same =>
        check_budget one two (seq.bounds _ (by simp [member])).2
          ((seq.bounds _ (by simp)).2.trans (by decide)) (same.trans body)⟩ }

/-- The transaction of the concrete memory. It has no witness. -/
def spending (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000) : Tx :=
  .legacy (Spend.TxRead.body (mem unlocking locking .none) tx)
    (by simp [inputs_list (wit := .none) one two])

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every key-hash redeem script. No assumption about the memory,
the stack or the runtime is left. -/
theorem runs {coin : Coin} (size : digest.length = 20)
    (rules : flags.p2sh = true ∧ flags.witness = false) (one : unlocking.length ≤ 10000)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, key, redeem])) (few : prior.length ≤ 898)
    (lock : redeem.data = Script.payToPubKeyHashScript inner) (width : inner.length = 20)
    (pays : coin.output.scriptPubKey.code.val = Spend.payToScriptHashScript digest) :
    ∃ vm pair main alt s,
      ReturnedHash access Live respond old vm pair main alt
        (regs (Spend.payToScriptHashScript digest) flags)
        (mem unlocking (Spend.payToScriptHashScript digest) .none) 0x40010000
        (word unlocking.length) (word unlocking.length) s ∧
      Served access spendLibrary (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0
          (spending one (lock_short size))) (invoke s 0x10000) := by
  have two := lock_short size
  have room : redeemCost arena.strict (prior.length + 3) 64 +
      keyHashCost arena.strict 64 0x10000 ≤ 0x7f0000 := by
    have charge (n : Nat) : arena.strict.charge n = 8 * ((n + 7) / 8) := rfl
    simp only [redeemCost, keyHashCost, charge]
    omega
  have body : (spending one two).body =
      Spend.TxRead.body (mem unlocking (Spend.payToScriptHashScript digest) .none) tx := rfl
  have h := entry (sig := sig) (coins := [coin].map Coin.output) (tokens := prior ++ [sig, key])
    size rules one (by simpa using seq) (by simp) body room
  rw [← responds]
  have ordered : [coin].length = (spending one two).body.inputs.val.length := by
    rw [body, inputs_list one two]
    rfl
  have selected : (spending one two).body.inputs.val[0]? =
      some (Spend.TxRead.input (mem unlocking (Spend.payToScriptHashScript digest) .none)
        0x40000200) := by
    rw [body, inputs_list one two]
    rfl
  have joins : Concats access (Responds respond) arena.strict :=
    (services (unlocking := []) (locking := []) (wit := .none)).2
  have twice : Linked access Input (mem unlocking (Spend.payToScriptHashScript digest) .none)
      (btcdRV64DupNBase, btcdRV64DupN) := code_linked one two (by pick_image)
  have run := ScriptHash.agree_scriptHashKeyHash h joins (verify one two) twice (by decide)
    ordered selected rfl (input_script one two) pays seq few lock width
  exact run

end BtcLean.Impl.ISA.RV64.Example
