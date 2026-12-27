import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.StateInvalid
import BtcLean.Impl.ISA.X86.Chain.TxReject.TxFaultKnown

/-!
  # The rejections of CheckTransaction in Core on x86-64

  The function has nine places that reject a transaction. Eight of them request a block
  for the reason. The reason for a coinbase script of the wrong size fits into the
  string object. The code copies the reasons from the read-only data and from operands.

  Checked claims:
  * `TxSite.desk`, `TxSite.deep`: the places of a rejection.
  * `faultCall`: the call that records the rejection. All nine places share it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid (Deep)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs ret : Word} {tx : Tx} {g : Flags} {c : TxFault} {n : Nat}

/-- The offset of the code of a rejection. -/
def faultBase : TxFault → Word
  | .noInputs => 0x81faca#64
  | .noOutputs => 0x81f9c8#64
  | .oversize => 0x81f83d#64
  | .negative => 0x81f90a#64
  | .large => 0x81fc91#64
  | .total => 0x81fd34#64
  | .duplicate => 0x81fbbf#64
  | .script => 0x81fecb#64
  | .null => 0x81ffb6#64

/-- The code that returns the strings. -/
def faultTail : TxFault → Word
  | .duplicate => 0x81fc49#64
  | .script | .null => 0x81ff5a#64
  | _ => 0x81fa5f#64

/-- The places of a rejection. -/
theorem TxSite.desk (site : TxSite p H tx r m) (c : TxFault) :
    Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m := by
  obtain ⟨_, _, stack, _, stackTaken, _, ⟨state, stateTaken, _, _, _⟩, stateGap, _, _, _⟩ := site
  have low : r 4 - 264#64 - 4272#64 = r 4 - 4536#64 := by
    rw [BitVec.sub_sub]
    rfl
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := state
  constructor
  case stackIn => exact ⟨(r 4 - 4552#64, 4288), by simp, by rw [low]; region⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨(r 4 - faultSlot c, 32), by simp, .refl⟩
  case twoIn => exact ⟨(r 4 - 104#64, 32), by simp, .refl⟩
  all_goals
    try rw [low]
    first
      | exact stateTaken
      | exact taken_part stackTaken (by region)
      | region
      | (cases c <;> simp only [faultSlot] <;>
          first
            | region
            | exact taken_part stackTaken (by region))

/-- The stack for the function that records a rejection. -/
theorem TxSite.deep (site : TxSite p H tx r m) (c : TxFault) :
    Deep p H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m := by
  obtain ⟨_, _, stack, _, stackTaken, _, _, stateGap, _, _, _⟩ := site
  have low : r 4 - 264#64 - 4288#64 = r 4 - 4552#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case inside => exact ⟨(r 4 - 4552#64, 4288), by simp, by rw [low]; exact .refl⟩
  all_goals
    rw [low]
    first
      | exact taken_part stackTaken (by region)
      | region
      | (cases c <;> simp only [faultSlot] <;> region)

/-- What a rejection starts with. The state has no verdict yet. -/
structure Rejecting (p : Permissions) (H : Heap (UserData p)) (c : TxFault)
    (r u : Nat → Word) (m : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image m
  /-- The places. -/
  desk : Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m
  /-- The stack for the call. -/
  deep : Deep p H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m
  /-- The state. -/
  fresh : FreshState (user p) H (r 6) m
  /-- The texts. -/
  texts : Constant p coreAMD64TransactionTextsBase coreAMD64TransactionTexts m
  /-- The start of the text for equal inputs. -/
  repeated : Constant p coreAMD64RepeatedTextBase coreAMD64RepeatedText m
  /-- There is room for three requests. -/
  room : ∃ k, H.room m (k + 3)
  /-- The registers. -/
  regs : TxRegs r u

/-- The call of `ValidationState::Invalid`. Both strings exist. -/
theorem faultCall (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (desk : Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m)
    (deep : Deep p H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m)
    (code : Linked p CoreBlockAMD64.image heap) (later : Later (user p) m heap)
    (ready : Ready (user p) H (txDesk c r) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) 1 n m heap)
    (small : n + 1 ≤ 57344) (room : ∃ k, H.room m (k + 3))
    (back : readLE heap (r 4 - 272#64) 8 = ret) (link : Canonical ret)
    (df : Forward u) (u4 : u 4 = r 4 - 272#64) (u7 : u 7 = r 6) (u6 : u 6 = 1#64)
    (u2 : u 2 = r 4 - faultSlot c) (u1 : u 1 = r 4 - 104#64) (u3 : u 3 = r 4 - 88#64)
    (mark : u (faultMark c) = r 4 - faultSlot c + 16#64) :
    Leads p lib ⟨coreAMD64TxInvalidBase, u, g, heap, fs⟩
      (Reached ret fs (TxFaultKnown p H c r m)) := by
  obtain ⟨⟨x, y, x1, xs, y1, ys, none, texts⟩, fresh⟩ := ready
  refine leads_handed (leads_invalid .tx (old := heap) (sp := r 4 - 264#64) host code heaps
    (by rwa [u4, back]) df (by rw [u4, BitVec.sub_sub]; rfl) (by region) desk deep texts x1 y1
    ⟨by omega, by omega⟩ fresh (texts.room room 2 (by decide)) u7 u6 u2 u1 (by decide)) host.keep
    fun q g out top kept df _ ⟨q0, _, now⟩ same => ?_
  rw [u4, back]
  refine reached ⟨?_, df, (kept 3 (by decide)).trans u3, (kept _ ?_).trans mark, q0,
    code.frozen same, later.frozen same, x, y, x1, y1, none, now⟩
  · rw [top, u4]
    bv_omega
  · cases c <;> decide

set_option hygiene false in
/-- The facts that every rejection needs. The argument is the offset of the string object. -/
macro (name := xTxOpen) "x_tx_open " c:term:max o:num : tactic => `(tactic|
  (obtain ⟨code, desk, deep, fresh, texts, repeated, room, ⟨u4, u12, df⟩⟩ := h
   have later : Later (user p) m m := .refl
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have call := @faultCall p lib H m (r := r) (fs := fs) (c := $c) (host := host) (heaps := heaps)
     (desk := desk) (deep := deep) (room := room)
   dsimp only [faultBase, faultTail, faultSlot, faultMark] at *
   have code' := code .checkTransaction
   have one : Owned (reads p) (writes p) 8 (r 4 - BitVec.ofNat 64 $o, 32) := desk.one
   have two : Owned (reads p) (writes p) 8 (r 4 - 104#64, 32) := desk.two
   have stack : Owned (reads p) (writes p) 16 (r 4 - 4536#64, 4272) := by
     have := desk.stack
     rwa [BitVec.sub_sub] at this
   have source : Shown (reads p) 16 (0xc87020#64, 160) := texts.shown
   have sourceFixed : Fixed (writes p) (0xc87020#64, 160) := texts.fixed
   have source' : Shown (reads p) 16 (0xc1b430#64, 16) := repeated.shown
   have sourceFixed' : Fixed (writes p) (0xc1b430#64, 16) := repeated.fixed
   clear texts repeated))

set_option hygiene false in
/-- One rejection with a block for the reason. The arguments are the rejection, the length of
the reason, one more, the offset of the string object, the return addresses of the two calls
and the offset of the last code. -/
macro (name := xTxFault) "x_tx_fault " c:term:max n:num k:num o:num ask:num tell:num
    t:num : tactic => `(tactic|
  (x_tx_open $c $o
   have start : Texts (user p) H (txDesk $c r) 0 [] m m := .start .refl
   dsimp only [txDesk, faultSlot] at start
   x_run code'
   refine leads_pause (known := fun mid => Changes [(r 4 - BitVec.ofNat 64 $o, 32),
       (r 4 - 104#64, 32), below (r 4 - 264#64)] m mid ∧
       readLE mid (r 4 - 272#64) 8 = BitVec.ofNat 64 $ask ∧
       readLE mid (r 4 - 104#64) 8 = r 4 - 88#64 ∧ readLE mid (r 4 - 96#64) 8 = 0#64 ∧
       Linked p CoreBlockAMD64.image mid ∧ Later (user p) m mid)
     ⟨by region, by x_fact, by x_fact, by x_fact, by assumption, by assumption⟩ ?_
   clear code' code later
   rintro mid ⟨early, back, ptr, size, code, later⟩
   have places : Since H [] [(r 4 - BitVec.ofNat 64 $o, 32), (r 4 - 104#64, 32),
       below (r 4 - 264#64)] 0 m mid :=
     .changes early (by simpa using ⟨desk.oneTaken, desk.twoTaken, desk.stackTaken⟩)
   have canon : Canonical (readLE mid (r 4 + 18446744073709551344#64) 8) := by
     rw [show r 4 + 18446744073709551344#64 = r 4 - 272#64 by x_fact, back, Canonical]
     decide
   x_heap (leads_new (H := H) (n := $k) heaps (link := by simpa only [↓readPut] using canon)
     (room := room.imp fun k all => places.room _ (room_fewer (n := 2) all)))
     with q out same keeps grant
   obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
   rw [q0] at grant
   obtain ⟨own, gapOne, gapTwo, gapStack⟩ := desk.block places grant
   replace own : Owned (reads p) (writes p) 16 (d, $k) := own
   have hold : Copy mid out (r 4 - 104#64) (r 4 - 104#64) 32 :=
     (Since.grant grant).copy (places.owned desk.twoTaken) (by simpa using by region)
   have ptr' : readLE out (r 4 - 104#64) 8 = r 4 - 88#64 := by x_fact
   have size' : readLE out (r 4 - 96#64) 8 = 0#64 := by x_fact
   clear back canon ptr size hold
   have code' := code .checkTransaction
   x_run code'
   refine leads_pause (known := fun fin => Ready (user p) H (txDesk $c r) (r 6)
       (r 4 - BitVec.ofNat 64 $o) (r 4 - 104#64) 1 $n m fin ∧
       readLE fin (r 4 - 272#64) 8 = BitVec.ofNat 64 $tell ∧
       Linked p CoreBlockAMD64.image fin ∧ Later (user p) m fin)
     ⟨desk.inlineAny start fresh early grant (by simpa using by region) (by decide) (by region)
       (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact), by x_fact, by assumption,
       by assumption⟩ ?_
   clear code' code later early places grant ptr' size'
   rintro fin ⟨ready, back, code, later⟩
   refine from_there (call _ _ _ _ _ code later ready (by decide) back
     (by rw [Canonical]; decide) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
     (by x_fact) (by x_fact) (by x_fact)) ?_
   rintro v g out known
   first
     | exact reached known
     | (have code' := known.code .checkTransaction
        x_run code' $t
        exact reached known)))

end BtcLean.Impl.ISA.X86.Chain
