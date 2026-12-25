import BtcLean.Impl.ISA.RV64.OpCheckSigAgree
import BtcLean.Impl.ISA.RV64.SpendAgree
import BtcLean.Impl.ISA.RV64.SpendShared

/-!
  # The assumptions of the key script theorem hold together on RV64

  The theorem about P2PK spends in btcd assumes facts about the memory, the
  linked program, the Go runtime and the library functions. If two of them
  contradicted each other, the theorem would say nothing. The concrete state of
  the P2SH theorems meets these assumptions too.

  Checked claims:
  * The concrete state meets all assumptions for every key script, for every
    unlocking script of data pushes and for all flags. The witness rule needs
    the P2SH rule, as in btcd.
  * So the binary, started in this state, answers as the Script rule. No
    assumption about the state or the runtime is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxRead (Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base dispatchBase invoke DispatchStack)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.OpCheckSig (KeyEntry KeyCalls Far)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (checkArea)

set_option maxRecDepth 32768

variable {unlocking pk : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {prior : List Script.Token} {sig key : Script.Token} {live wide : Word → Prop} {x tab : Word}
  {n : Nat} {m : Memory} {S V E : Service} {a : StackArea}

private theorem Far.wider (le : ∀ x, live x → wide x) (h : Far access live old x) :
    Far access wide old x := ⟨h.read, le x h.live, h.away⟩

private theorem Loaded.wider {code : Array (BitVec 8)} {allowed : Prop}
    (le : ∀ x, live x → wide x) (h : Loaded live old m x code allowed) :
    Loaded wide old m x code allowed := ⟨h.1, h.2.1, h.2.2.1.mono le, h.2.2.2⟩

private theorem Images.wider (le : ∀ x, live x → wide x)
    (h : OpCheckSig.Images access live old S V E a tab m) :
    OpCheckSig.Images access wide old S V E a tab m where
  services s mem x here := have k := h.services s mem x here; ⟨Far.wider le k.1, k.2⟩
  data t mem := have k := h.data t mem; ⟨k.1.mono fun _ => Far.wider le, k.2⟩
  code t mem := Loaded.wider le (h.code t mem)
  slot := h.slot.mono fun _ => Far.wider le
  records := h.records.mono fun _ => Far.wider le
  hits := h.hits.mono fun _ => Far.wider le
  scalar := ⟨Far.wider le h.scalar.1, h.scalar.2⟩
  barrier := ⟨h.barrier.1.mono fun _ => Far.wider le, h.barrier.2⟩
  guard := ⟨h.guard.1.mono fun _ => Far.wider le, h.guard.2⟩
  bound := h.bound

private theorem Spans.wider {P Q : Word → Prop} (le : ∀ x, P x → Q x) (h : Spans P m x) :
    Spans Q m x where
  header := h.header.mono le
  ins := h.ins.mono le
  outs := h.outs.mono le
  input j hj := (h.input j hj).mono le
  output j hj := (h.output j hj).mono le
  unlock j hj := (h.unlock j hj).mono le
  lock j hj := (h.lock j hj).mono le

private theorem input_live (x : Word) (input : Input x) : Live x := .inl input

/-- A key script has at most 522 bytes. -/
theorem key_short (lock : Spend.KeyScript pk key) : pk.length ≤ 10000 :=
  lock.length_le.trans (by decide)

/-- The input has no witness. -/
theorem no_witness (one : unlocking.length ≤ 10000) (two : pk.length ≤ 10000) :
    (arguments one two).WitnessFields Live 0 := by
  have at_ {b : Word} (lo : 0x30000000 ≤ b.toNat) (hi : b.toNat + 8 ≤ 0x50000000) :
      Span Live b 8 := (high_input lo hi).mono input_live
  exact {
    length := (⟨⟨by decide, readable (by decide)⟩,
      off_frame (high_input (by decide) (by decide)) (by decide) (by decide),
      input_word one two (i := 9) (by decide)⟩ : Spend.Field (DataAccess access.readable)
        (mem unlocking pk) old (0x40000200 + 72) 0)
    fits := by decide
    sizeLive := at_ (by decide) (by decide)
    dataLive := at_ (by decide) (by decide)
    slotLive := at_ (b := 0x40000100) (by decide) (by decide)
    lengthLive := at_ (b := 0x40000200 + 72) (by decide) (by decide) }

/-- The frames of the dispatcher miss the objects and the inputs. -/
theorem dispatch_stack {vm main : Word} (vmIn : Within vm 440) (mainIn : Within main (24 * 1003)) :
    DispatchStack access Live old vm main where
  read := readable (by decide)
  write := writable (by decide) (by decide)
  aligned := by decide
  outside _ _ span gap := off_frame (outer_input span gap) (by decide) (by decide)
  engine := arena_frame vmIn (by decide) (by decide)
  item i hi := arena_frame mainIn (n := 136) (by decide) (by decide) i (by omega)

/-- The runtime answers the calls of Execute. -/
theorem key_calls {vm pair main alt : Word} {s : State}
    (unlock : Spend.PushSequence unlocking (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (one : unlocking.length ≤ 10000) (few : prior.length ≤ 900)
    (ret : Returned access Live respond old vm pair main alt (regs pk flags)
      (mem unlocking pk) 0x40010000 (word unlocking.length) (word unlocking.length) s) :
    KeyCalls access Live respond arena.strict (hashes unlocking pk) silent silent
      (checkArea old 0x10000) (mem unlocking pk) (regs pk flags) old vm pair main 0x10000
      0x40010000 (word unlocking.length) (prior.map Script.Token.byteSize).sum prior.length flags
      ctx pk sig key (invoke s 0x10000) := by
  have two := key_short lock
  obtain ⟨_, allocated, -, last, success⟩ := ret
  obtain ⟨vmIn, pairIn, mainIn, stage⟩ := placed (started one two) allocated (.tail .refl last)
  have h : Held vm pair main 0x7f0000 s.mem := ⟨vmIn, pairIn, mainIn, stage⟩
  refine ⟨Busy s.mem, h.drop, h.pairs, h.slots (by omega),
    box_runtime (busy_stage stage.room) (by decide), fun u step w via path at_ locked => ?_⟩
  have now : Held vm pair main (0x7f0000 - 344) w.mem :=
    ⟨vmIn, pairIn, mainIn, (box_stage (start := invoke s 0x10000) stage (by decide) via).run path⟩
  have fields := OpCheckSig.popped_fields (d := prior.length) (s := s) locked success
    at_.2.2.fields
  have deeper : Held vm pair main (0x7f0000 - 344)
      (storeLE 8 w.mem (vm + 296) (word prior.length)) := now.depth _
  have same : Spend.TxRead.body (storeLE 8 w.mem (vm + 296) (word prior.length)) (vm + 8) =
      Spend.TxRead.body (mem unlocking pk) tx := by
    have bytes (x : Word) (far : Far access Input old x) :
        storeLE 8 w.mem (vm + 296) (word prior.length) x = mem unlocking pk x := by
      have one_ : Span Live x 1 := ⟨by have := x.isLt; omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        exact (BitVec.add_zero x).symm ▸ Or.inl far.live⟩
      have place : (vm + 296).toNat = vm.toNat + 296 :=
        Pinned.place (n := 440) (by unfold Within at vmIn; omega) (i := 296) (by decide)
      refine (ScriptHash.byte_of_read ((arena_input (k := 8) ?_ far.live).read_store _ _)).trans
        (ScriptHash.byte_of_read (at_.2.2.kept x 1 one_ (ScriptHash.at_byte far.away)))
      unfold Within at vmIn ⊢
      omega
    have source := spans one two
    have header : Spend.TxRead.SameHeader (storeLE 8 w.mem (vm + 296) (word prior.length)) tx
        (vm + 8) := fun k => (fields.tx k).trans
      (Spans.keep bytes (source.header.field (8 * k.val) 8 (by have := k.isLt; omega))).symm
    exact header.body.trans (source.body bytes)
  have cost := check_budget (c := OpCheckSig.engineCall (regs pk flags) vm pair 0x40010000
    (word unlocking.length) (prior.map Script.Token.byteSize).sum sig key) (script := pk) one two
    (unlock.bounds sig (by simp)).2 lock.length_le same
  exact ⟨⟨now.shared, cost.trans (le_trans (by decide) now.stage.room)⟩,
    fun t bit done answer => by
      rw [answer] at done
      obtain ⟨-, u, eq, pushed⟩ := done
      exact now.closes (by omega) (by omega) eq pushed⟩

/-- The concrete state meets all assumptions about btcd's engine for key
scripts. -/
theorem keyEntry (paired : flags.witness = true → flags.p2sh = true)
    (one : unlocking.length ≤ 10000) (unlock : Spend.PushSequence unlocking (prior ++ [sig]))
    (lock : Spend.KeyScript pk key) (few : prior.length ≤ 900)
    (body : ctx.tx.body = Spend.TxRead.body (mem unlocking pk) tx) :
    KeyEntry access Live respond arena.strict (hashes unlocking pk) silent silent
      (checkArea old 0x10000) 0x1000 32 (mem unlocking pk) (regs pk flags) old 0x10000 (pk := pk)
      (arguments one (key_short lock)) flags ctx prior sig key := by
  have two := key_short lock
  have start := started one two
  obtain ⟨ours, theirs⟩ := script_spans one two
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    nocache := rfl
    size := rfl
    unlocking := parse_input one two ours (fun _ => unlocking_byte one two) one unlock.parses
    locking := parse_input one two theirs (fun _ => locking_byte one two) two lock.1
    spans := Spans.wider (fun _ => Far.wider input_live) (spans one two)
    aligned := aligned one two
    sized := sized one two
    body := body.symm
    witness := fun on => ⟨paired on, no_witness one two,
      code_live one two (by pick_image), code_live one two (by pick_image)⟩
    setup := setup one two
    parser := parser one two
    stack := stack one two
    engine := loop one two
    execute := code_live one two (by pick_image)
    dispatch := code_live one two (by pick_image)
    checks := ⟨⟨code_live one two (by pick_image), code_live one two (by pick_image),
      code_live one two (by pick_image), data_live one two (by pick_image)⟩,
      ⟨code_live one two (by pick_image), code_live one two (by pick_image),
      code_live one two (by pick_image)⟩⟩
    opcode := Images.wider input_live (images one two)
    free := free
    depths := ⟨depths, by decide⟩
    covers := services.1.covers
    calls := services.1.calls
    objects := objects start
    apart := fun vm pair t via =>
      have h := pair_within start via
      ⟨arena_clear h.1, arena_clear h.2.1⟩
    allocations := allocations start
    later := fun vm pair main alt s ret => by
      have calls := key_calls (ctx := ctx) unlock lock one few ret
      obtain ⟨_, allocated, -, last, -⟩ := ret
      obtain ⟨vmIn, pairIn, mainIn, -⟩ := placed start allocated (.tail .refl last)
      exact ⟨arena_frame pairIn (by decide) (by decide), dispatch_stack vmIn mainIn,
        arena_frame mainIn (by decide) (by decide), calls⟩ }

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every key script and every sequence of data pushes. No
assumption about the memory, the stack or the runtime is left. -/
theorem runs_key {coin : Coin} (paired : flags.witness = true → flags.p2sh = true)
    (one : unlocking.length ≤ 10000) (unlock : Spend.PushSequence unlocking (prior ++ [sig]))
    (lock : Spend.KeyScript pk key) (few : prior.length ≤ 900)
    (pays : coin.output.scriptPubKey.code.val = pk) :
    ∃ vm pair main alt s,
      Returned access Live respond old vm pair main alt (regs pk flags) (mem unlocking pk)
        0x40010000 (word unlocking.length) (word unlocking.length) s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0 (spending one (key_short lock)))
        (invoke s 0x10000) := by
  have two := key_short lock
  have body : (spending one two).body = Spend.TxRead.body (mem unlocking pk) tx := rfl
  have h := keyEntry (ctx := ⟨[coin].map Coin.output, 0, spending one two⟩) paired one unlock lock
    few body
  have ordered : [coin].length = (spending one two).body.inputs.val.length := by
    rw [body, inputs_list one two]
    rfl
  have selected : (spending one two).body.inputs.val[0]? =
      some (Spend.TxRead.input (mem unlocking pk) 0x40000200) := by
    rw [body, inputs_list one two]
    rfl
  rw [← responds]
  have run := OpCheckSig.agree_keyScript h ordered selected rfl (input_script one two) pays
    (.inr rfl) unlock lock one few
  exact run

end BtcLean.Impl.ISA.RV64.Example
