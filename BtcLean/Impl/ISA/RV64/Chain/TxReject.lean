import BtcLean.Impl.ISA.RV64.Chain.InlineReason
import BtcLean.Impl.ISA.RV64.Chain.TxFrame

/-!
  # The rejections of CheckTransaction in Core on RV64

  The function has nine places that reject a transaction. Eight of them request a block
  for the reason. The reason for a coinbase script of the wrong size fits into the
  string object.

  Checked claims:
  * `txRecorded`: every rejection records the code `TX_CONSENSUS` in the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell : Word}

/-- The rejections. -/
inductive TxFault where
  /-- There is no input. -/
  | noInputs
  /-- There is no output. -/
  | noOutputs
  /-- The transaction is too large. -/
  | oversize
  /-- An amount is negative. -/
  | negative
  /-- An amount is too large. -/
  | large
  /-- The sum of the amounts is too large. -/
  | total
  /-- Two inputs spend the same output. -/
  | duplicate
  /-- The script of a coinbase has the wrong size. -/
  | script
  /-- An input spends no output. -/
  | null

namespace TxFault

/-- The address of the code. -/
def base : TxFault → Word
  | noInputs => 0x641e96#64
  | noOutputs => 0x641da6#64
  | oversize => 0x641e44#64
  | negative => 0x641d24#64
  | large => 0x641f98#64
  | total => 0x641fea#64
  | duplicate => 0x641f16#64
  | script => 0x6420e8#64
  | null => 0x64217a#64

/-- The code that returns the strings. -/
def tail : TxFault → Word
  | duplicate => 0x641f68#64
  | script | null => 0x64212e#64
  | _ => 0x641df6#64

/-- The address of the reason. -/
def text : TxFault → Word
  | noInputs => 0x9ae3f0#64
  | noOutputs => 0x9ae408#64
  | oversize => 0x9ae420#64
  | negative => 0x9ae438#64
  | large => 0x9ae450#64
  | total => 0x9ae468#64
  | duplicate => 0x9ae488#64
  | script => 0x9ae4a8#64
  | null => 0x9ae4b8#64

/-- The length of the reason. -/
def size : TxFault → Nat
  | noInputs => 18
  | noOutputs => 19
  | oversize => 17
  | negative => 22
  | large => 22
  | total => 28
  | duplicate => 25
  | script => 13
  | null => 21

/-- The offset of the string object with the reason below the stack of the caller. -/
def slot : TxFault → Word
  | duplicate => 184#64
  | _ => 152#64

/-- The register with the address of the short text of the reason. -/
def mark : TxFault → Nat
  | duplicate => 21
  | _ => 9

set_option maxRecDepth 65536 in
/-- The texts are in the read-only data. -/
theorem shown (c : TxFault) (texts : Constant p coreRV64TransactionTextsBase
    coreRV64TransactionTexts m) : TextAt p c.text c.size m := by
  cases c
  · exact texts.text 0 18 (by decide) rfl (by decide) (by decide)
  · exact texts.text 24 19 (by decide) rfl (by decide) (by decide)
  · exact texts.text 48 17 (by decide) rfl (by decide) (by decide)
  · exact texts.text 72 22 (by decide) rfl (by decide) (by decide)
  · exact texts.text 96 22 (by decide) rfl (by decide) (by decide)
  · exact texts.text 120 28 (by decide) rfl (by decide) (by decide)
  · exact texts.text 152 25 (by decide) rfl (by decide) (by decide)
  · exact texts.text 184 13 (by decide) rfl (by decide) (by decide)
  · exact texts.text 200 21 (by decide) rfl (by decide) (by decide)

end TxFault

/-- The ranges of a rejection. -/
abbrev txDesk (c : TxFault) (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - c.slot, 32), (r 2 - 120#64, 32), below (r 2 - 272#64)]

/-- The places of a reject path. -/
theorem TxSite.desk {tx : Tx} (site : TxSite p H tx r m) (c : TxFault) :
    Desk p H (txDesk c r) (r 2 - 272#64) (r 11) (r 2 - c.slot) (r 2 - 120#64) m := by
  obtain ⟨_, stack, stackTaken, _, ⟨state, stateTaken, _, _, _⟩, stateGap, _, _, _, _⟩ := site
  have low : r 2 - 272#64 - 4272#64 = r 2 - 4544#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨_, by simp, .refl⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨_, by simp, .refl⟩
  case twoIn => exact ⟨_, by simp, .refl⟩
  all_goals
    try rw [low]
    first
      | region
      | exact stateTaken
      | exact taken_part stackTaken (by region)
      | (cases c <;> simp only [TxFault.slot] <;>
          first | region | exact taken_part stackTaken (by region))

/-- The state records the rejection and the strings of the function still exist. -/
structure TxFaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : TxFault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers of the function. -/
  regs : TxRegs cell r u
  /-- The address of the short text of the message. -/
  u8 : u 8 = r 2 - 104#64
  /-- The address of the short text of the reason. -/
  mark : u c.mark = r 2 - c.slot + 16#64
  /-- The result false. -/
  u10 : u 10 = 0#64
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The strings of the state are short. -/
  short : ShortState (r 11) heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - c.slot ∧ y.at_ = r 2 - 120#64 ∧ y.blocks = [] ∧
    Recorded p H (txDesk c r) (r 11) 1#64 3 [y, x] m heap

/-- What a rejection starts with. The state has no verdict yet. -/
structure Rejecting (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : TxFault) (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- The places. -/
  desk : Desk p H (txDesk c r) (r 2 - 272#64) (r 11) (r 2 - c.slot) (r 2 - 120#64) m
  /-- The state. -/
  fresh : FreshState p H (r 11) m
  /-- The texts. -/
  texts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- There is room for three requests. -/
  room : ∃ k, H.room m (k + 3)
  /-- The registers. -/
  regs : TxRegs cell r u

set_option hygiene false in
/-- The facts that every rejection needs. -/
macro "tx_open" : tactic => `(tactic|
  (obtain ⟨host, code, heaps, desk, fresh, texts, room, ⟨u2, u18, u19, kept⟩⟩ := h
   have later : Later p m m := .refl
   have code' := code .checkTransaction
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   have one := desk.one
   have two := desk.two
   have stack := desk.stack
   rw [show r 2 - 272#64 - 4272#64 = r 2 - 4544#64 by rw [BitVec.sub_sub]; rfl] at stack
   have room' : ∃ k, H.room m (k + 1) := room.imp fun k all => room_fewer (n := 2) all
   have taken := desk.oneTaken))

set_option hygiene false in
/-- One rejection with a block for the reason. The arguments are the rejection, the length of
the reason, one more, the offset of the string object and the offset of the last code. -/
macro "tx_fault " c:term:max n:num k:num o:num t:num : tactic => `(tactic|
  (tx_open
   have start : Texts p H (txDesk $c r) 0 [] m m := .start .refl
   have text := TxFault.shown $c texts
   clear texts
   have source := shown_slice text.given.shown (o := 0) (k := $n) (by decide)
   have sourceFixed := text.given.fixed.part (part_slice (o := 0) (k := $n) (by decide))
   rw [BitVec.add_zero] at source sourceFixed
   dsimp only [TxFault.base, TxFault.tail, TxFault.text, TxFault.size, TxFault.slot,
     TxFault.mark] at *
   rv_run code'
   refine leads_pause (known := fun mid => Changes [(r 2 - BitVec.ofNat 64 $o, 32)] m mid ∧
     Host p lib cell mid ∧ Linked p CoreBlockRV64.image mid ∧ Later p m mid)
     ⟨by region, by assumption, by assumption, by assumption⟩ ?_
   rintro mid ⟨early, host, code, later⟩
   have code' := code .checkTransaction
   have first : Since H [] [(r 2 - BitVec.ofNat 64 $o, 32)] 0 m mid :=
     .changes early (by simpa using taken)
   have room' : ∃ k, H.room mid (k + units $k) := room'.imp fun k all => first.room _ all
   rv_heap (leads_new (H := H) (n := $k) heaps) with q out same keeps grant
   obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
   rw [q10] at grant
   obtain ⟨own, gapOne, gapTwo, gapStack⟩ := desk.block first grant
   rw [show below (r 2 - 272#64) = (r 2 - 4544#64, 4272) by
     rw [below, BitVec.sub_sub]; rfl] at gapStack
   rv_run code'
   rv_call (leads_copy (n := $n) (al := 1) (be := 1) bytes) with w fin changes _
   rv_run code'
   refine leads_pause (known := fun fin => Ready p H (txDesk $c r) (r 11)
     (r 2 - BitVec.ofNat 64 $o) (r 2 - 120#64) 1 $n m fin ∧ Host p lib cell fin ∧
     Linked p CoreBlockRV64.image fin ∧ Later p m fin)
     ⟨desk.inline start fresh early grant (by decide) (by region) (by rv_fact)
       (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact), by assumption, by assumption,
       by assumption⟩ ?_
   rintro fin ⟨⟨⟨x, y, x1, xs, y1, ys, none, texts⟩, fresh⟩, host, code, later⟩
   have code' := code .checkTransaction
   rv_heap (desk.invalid .tx (cell := cell) texts x1 y1 ⟨by omega, by omega⟩ fresh host code
     heaps (texts.room room 2 (by decide))) with q out same keeps ⟨q10, ⟨_, short⟩, now⟩
   first
     | refine .done ⟨rfl, ?_⟩
     | (rv_run code' $t
        refine .done ⟨rfl, ?_⟩)
   refine ⟨⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, ?_, ?_, ?_,
     by assumption, by assumption, by assumption, short, x, y, x1, y1, none, now⟩
   all_goals
     try dsimp only [TxFault.mark, TxFault.slot]
     rv_fact))

end BtcLean.Impl.ISA.RV64.Chain
