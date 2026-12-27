import BtcLean.Impl.ISA.ItemSlice
import BtcLean.Impl.ISA.TapscriptKept
import BtcLean.Impl.ISA.X86.NewItem
import BtcLean.Impl.ISA.X86.NumberCalls
import BtcLean.Impl.ISA.X86.OpCheckSigImageNow
import BtcLean.Impl.ISA.X86.SigAddPops
import BtcLean.Impl.ISA.X86.SigAddRun

/-!
  # btcd's CHECKSIGADD opcode from its entry to its return on x86-64

  This joins the three pops, the signature check and the push of the number. The
  stack may hold any items.

  Checked claims:
  * Every run from the entry returns. With a key, a number of at most four bytes
    and a signature on the stack, and with an answer of the BIP342 rule, the
    opcode returns nil. The number or its successor replaces the three items.
  * In every other case the opcode returns an error.
  * Apart from the runtime only the main stack and the budget of the input
    change.
  * These claims hold with every signature cache whose contract the caller gives.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (Budget TapscriptCheck accepts discourages remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)
open BtcLean.Impl.ISA.X86.Taproot (CallTools Fails error_signCost signCost)
open BtcLean.Script (ScriptNum.encode ScriptNum.read SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm main sp g link x stk ret base sc : Word}
  {D d e fee most slots cost depth : Nat} {I : Word → Prop} {start first m : Memory} {q : Args}
  {s t u : State} {ctx : SpendContext} {annex : Option (List UInt8)} {num : Word} {n : Int}
  {ext : ScriptPathExtension} {w : BitVec 32} {l : Fields} {rest : List Item} {key sig : Item}

/-- After a CALL the word below the stack pointer is the return address, so one more store of it
changes nothing. -/
theorem enters_of (h : Calls base ret sp g s) : Enters base ret sp g s.mem s := by
  refine ⟨h.run, funext fun y => ?_⟩
  by_cases near : (y - (sp - 8)).toNat < 8
  · have at_ : y = sp - 8 + word (y - (sp - 8)).toNat := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [at_, ← readLE_byte s.mem (sp - 8) (w := 8) le_rfl near,
      ← readLE_byte (storeLE 8 s.mem (sp - 8) ret) (sp - 8) (w := 8) le_rfl near, h.link,
      show readLE (storeLE 8 s.mem (sp - 8) ret) (sp - 8) 8 = ret from Scan.read_eight _ _ _]
  exact (ite_eq_right near).symm

/-- The places outside its frame that the opcode writes: the length and the rows of the stack,
and the budget. -/
abbrev addWritten (vm main x : Word) (slots : Nat) : List (Word × Nat) :=
  [(vm + 288 + 8, 8), (main, 24 * slots), (x + 60, 4)]

/-- The places of the stack are among them. -/
theorem ranges_written {r : Word × Nat} (one : r ∈ ScriptStack.ranges (vm + 288) main slots) :
    r ∈ addWritten vm main x slots := by
  simp only [ScriptStack.ranges, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact .head _
  exact .tail _ (.head _)

/-- The budget keeps its value during steps that change only the stack and the frame. -/
theorem tally_kept {heap : Memory}
    (b : Stage p H addLayout (ScriptStack.ranges (vm + 288) main slots) sp g D I start m l cost
      heap) (tally : GoOwned p H ⟨sp, D, 1064⟩ I (x + 60) 4 m)
    (far : DisjointRead (x + 60) 4 (vm + 288) 24 ∧ DisjointRead (x + 60) 4 main (24 * slots)) :
    readLE heap (x + 60) 4 = readLE m (x + 60) 4 := by
  refine b.effect.read tally.safe fun r one => ?_
  rcases List.mem_append.mp one with one | one
  · simp only [ScriptStack.ranges, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact (far.1.field 8 8 (by decide)).flip
    exact far.2.flip
  exact b.kept.clear (.owned (tally.after b.effect.grown)) r one

/-- The rule for the items of the stack. It gives the pushed bytes, the new budget and the other
items. -/
def addRule (w : BitVec 32) (policy : Bool) (accepted : List UInt8 → List UInt8 → Bool) :
    List Item → Option (List UInt8 × BitVec 32 × List Item)
  | key :: num :: sig :: rest => (ScriptNum.read false 4 num.bytes).bind fun n =>
      (tapscriptCheck w.toInt policy (accepted key.bytes sig.bytes) sig.bytes key.bytes).map
        fun ok => (ScriptNum.encode (n + if ok then 1 else 0), remaining w sig.bytes, rest)
  | _ => none

/-- What the opcode returns for a result of the rule. -/
def AddReturned (p : Permissions) (H : GoHeap) (vm main x : Word) (slots : Nat)
    (out : Option (List UInt8 × BitVec 32 × List Item)) (s t : State) : Prop :=
  match out with
  | some (bytes, left, rest) => t.regs 0 = 0 ∧
      PushOutcome p H (vm + 288) main slots rest bytes s.mem t.mem ∧
      readLE t.mem (x + 60) 4 = left.zeroExtend 64
  | none => t.regs 0 ≠ 0

/-- The pushed bytes were already new before some earlier steps. -/
theorem AddReturned.before {out : Option (List UInt8 × BitVec 32 × List Item)}
    (h : AddReturned p H vm main x slots out t u) (grown : H.Grown cost s.mem t.mem) :
    AddReturned p H vm main x slots out s u := by
  rcases out with _ | ⟨bytes, left, rest⟩
  · exact h
  obtain ⟨nil, ⟨y, same, new, holds⟩, value⟩ := h
  exact ⟨nil, ⟨y, same, new.before grown, holds⟩, value⟩

/-- The signature of the opcode is the third item. -/
def addSig : List Item → List UInt8
  | _ :: _ :: sig :: _ => sig.bytes
  | _ => []

/-- The heap that the opcode with the signature `sig` takes at most. -/
def addCost (H : GoHeap) (fee : Nat) (ext : ScriptPathExtension) (annex : Option (List UInt8))
    (sig : List UInt8) : Nat := H.charge 24 + (signCost H fee ext annex sig + H.charge 9)

/-- The frame of the opcode in terms of the tapscript modules. -/
theorem add_locals (h : Kept p H addLayout sp g D I start m l cost m)
    (cached : writerAssert.Cached p H m) :
    GoLocals writerAssert p H ⟨sp, D, 1064⟩ g I m m addArea l 0 m where
  frame := h.frame.rebase
  effect := .refl
  holds := h.holds
  inside := h.inside
  cached := cached

/-- The frame of the opcode after the check. -/
theorem add_kept {heap : Memory}
    (h : GoLocals writerAssert p H ⟨sp, D, 1064⟩ g I start first addArea l cost heap)
    (before : GoFrame p H ⟨sp, D, 1064⟩ g I m start) :
    Kept p H addLayout sp g D I m first l cost heap where
  frame := { h.frame with
    bound := before.bound
    mark := before.mark
    same := fun x mem => (h.frame.same x mem).trans (before.same x mem) }
  effect := h.effect.mono fun r mem => by
    simp only [addArea, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 1016), .head _, 0, rfl, le_rfl⟩
    exact ⟨_, .tail _ (.head _), .refl _⟩
  holds := h.holds
  inside := h.inside

/-- From the end of the last pop the opcode checks the signature, pushes the number and returns.
The stack holds the items `rest`. -/
theorem settles {key sig : List UInt8}
    (b : StackStage p H addLayout (addWritten vm main x slots) sp g D I start s.mem (vm + 288) main
      slots (popped q link num key) 0 rest s.mem) (run : Runs (sigAdd + 165) sp g s)
    (engine : q.vm = vm) (parsed : num = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 31)
    (slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap)
    (fine : s.regs 7 = 0) (tools : CallTools p lib H (D - 496) I start e fee most)
    (code : Linked p I start addText) (needs : PushCode p lib H d I start)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (tx : Spend.TxRead.Spans (fun x => p.readable x ∧ I x) start (vm + 8))
    (tally : GoOwned p H ⟨sp, D, 1064⟩ I (x + 60) 4 s.mem)
    (value : readLE s.mem (x + 60) 4 = w.zeroExtend 64) (sign : 0 ≤ w.toInt)
    (far : DisjointRead (x + 60) 4 (vm + 288) 24 ∧ DisjointRead (x + 60) 4 main (24 * slots))
    (cached : writerAssert.Cached p H s.mem) (canonical : link.toNat < 2 ^ 47)
    (deep : 128 + d ≤ D ∧ 16 ≤ e ∧ e + 600 ≤ D) (free : rest.length < slots)
    (room : signCost H fee ext annex sig + H.charge 9 ≤ H.room s.mem) :
    Served p lib (fun t => ∃ l, Runs link (sp + word 1024) g t ∧
      Stage p H addLayout (addWritten vm main x slots) sp g D I start s.mem l
        (signCost H fee ext annex sig + H.charge 9) t.mem ∧
      AddReturned p H vm main x slots
        ((tapscriptCheck w.toInt (discourages start vm) (accepts ctx annex key sig (some ext)) sig
          key).map fun ok => (ScriptNum.encode (n + if ok then 1 else 0), remaining w sig, rest))
        s t) s := by
  subst engine
  have frame := b.stage.kept.frame
  have same : ∀ y, I y → s.mem y = start y := frame.same
  have both : ∀ y, p.readable y ∧ I y → s.mem y = start y := fun y h => same y h.2
  have budget : Budget p H ⟨sp, D, 1064⟩ I s.mem x w := .of_owned tally value sign
  have user := needs.user
  refine (sigAddRun ⟨run, add_locals b.stage.kept cached⟩ slice fine (tools.now frame)
    (code.later frame fun _ => id) (keys.kept both fun _ => id) (sigs.kept both fun _ => id) full
    (check.kept tx same fun _ => id) (cache.now (fun _ => id) same) budget canonical deep.2
    (by omega)).bind
      fun u ⟨done, next⟩ => ?_
  rw [Taproot.discourages_kept check.flags both] at done
  -- The frame and the stack after the check.
  have charge := budget.charges (C := writerAssert) (sig := sig)
  have clear {o : Word} {k : Nat} (away : DisjointRead (x + 60) 4 o k) :
      Clear [(x + 60, 4)] o k := .single away
  have b1 : StackStage p H addLayout (addWritten q.vm main x slots) sp g D I start s.mem
      (q.vm + 288) main slots (popped q link num key) (0 + 0) rest
      (Taproot.charged s.mem x w sig) :=
    ⟨b.stage.step charge (fun r one => by
        rw [List.mem_singleton.mp one]
        exact .tail _ (.tail _ (.head _))) fun r one => by
          rw [List.mem_singleton.mp one]
          exact tally,
      b.owned.after charge.grown, b.holds.after b.owned charge.spent (clear far.1)
        (clear (by simpa [word] using far.2.field 0 (24 * rest.length) (by omega))), b.mine⟩
  have b2 := b1.turn (add_kept done.locals frame)
  have spent := b2.stage.effect.grown.room
  generalize answer : tapscriptCheck w.toInt (discourages start q.vm)
    (accepts ctx annex key sig (some ext)) sig key = out at done ⊢
  cases out with
  | none => exact .done ⟨_, done.1.1, b2.stage.weaken (by omega), done.1.2⟩
  | some bit =>
    have ⟨asks, u0, u3⟩ := done
    have enough : sig = [] ∨ 50 ≤ w.toInt := by
      by_contra! no
      unfold tapscriptCheck at answer
      rw [ite_eq_left ⟨no.1, by omega⟩] at answer
      cases answer
    have left := (next enough).value
    have number : u.regs 3 = BitVec.ofInt 64 (n + if bit then 1 else 0) := by
      rw [u3, parsed]
      cases bit
      · simp [counted]
      simp [counted, BitVec.ofInt_add]
    -- The push changes the stack, and it leaves the budget alone.
    have b3 : StackStage p H addLayout (ScriptStack.ranges (q.vm + 288) main slots) sp g D I start
        u.mem (q.vm + 288) main slots (kept q link num) 0 rest u.mem :=
      ⟨⟨b2.stage.kept, .refl⟩, b2.owned, b2.holds, fun _ mem => mem⟩
    refine b3.pushEncoding (enters_of asks.run) needs (by omega) asks.run.canonical u0
      number (by split <;> omega) free (by omega) (by simp [Avoid, Layout.top]) (by decide)
      fun t y bytes run new b4 => ?_
    have total := b2.stage.join (b4.stage.widen fun _ => ranges_written)
    refine Served.block (finish user (code.later b4.stage.kept.frame fun _ => id) bit
      ⟨run, add_locals b4.stage.kept (b4.stage.effect.cached asks.locals.cached)⟩ canonical)
      fun v ⟨leave, v0, vm⟩ => .done ⟨_, leave, vm ▸ total.weaken (by omega),
        v0, ⟨y, bytes, ?_, vm ▸ b4.holds⟩, ?_⟩
    · rw [vm]
      exact new.before b2.stage.effect.grown
    rw [vm]
    exact (tally_kept b4.stage ((tally.after charge.grown).after done.locals.effect.grown)
      far).trans left

/-- Every run of opcodeCheckSigAdd in a tapscript returns what the rule says for the items of the
stack. The inputs must not depend on the places that the opcode changes. -/
theorem add_run {xs : List Item}
    (enter : GoEnter p H depth 48 sigAdd btcdAMD64OpcodeCheckSigAdd I start s)
    (at_ : s.regs 6 = vm) (place : Span (fun y => p.readable y ∧ I y) (vm + 424) 8)
    (tap : readLE start (vm + 424) 8 ≠ 0) (code : Linked p I start addText)
    (pop : PopCode p lib H d I start) (push : PushCode p lib H d I start)
    (tools : CallTools p lib H (D - 496) I start e fee most)
    (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) main slots s.mem)
    (holds : Holds s.mem (vm + 288) main slots xs) (lax : Lax p I start (vm + 288))
    (seen : ∀ x ∈ xs, x.At p I start) (zero : ¬p.readable 0)
    (check : ∀ key ∈ xs, ∀ sig ∈ xs,
      TapscriptCheck p I start vm x ctx annex ext key.bytes sig.bytes most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (tx : Spend.TxRead.Spans (fun x => p.readable x ∧ I x) start (vm + 8))
    (tally : GoOwned p H ⟨s.regs 4, depth, 48⟩ I (x + 60) 4 s.mem)
    (value : readLE s.mem (x + 60) 4 = w.zeroExtend 64) (sign : 0 ≤ w.toInt)
    (far : DisjointRead (x + 60) 4 (vm + 288) 24 ∧ DisjointRead (x + 60) 4 main (24 * slots))
    (cached : writerAssert.Cached p H s.mem)
    (size : 1016 + D ≤ depth)
    (deep : (208 + d ≤ D ∧ 272 ≤ D) ∧ 16 ≤ e ∧ e + 600 ≤ D)
    (room : addCost H fee ext annex (addSig xs) ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      AddReturned p H vm main x slots (addRule w (discourages start vm)
        (fun key sig => accepts ctx annex key sig (some ext)) xs) s t ∧
      GoEffect p writerAssert H (s.regs 4) (addWritten vm main x slots ++ [(s.regs 4 + 8, 40)])
        (addCost H fee ext annex (addSig xs)) s.mem t.mem) s := by
  have user := push.user
  have small : 0 + H.charge 24 ≤ signCost H fee ext annex (addSig xs) := error_signCost
  unfold addCost at room ⊢
  have link := enter.canonical
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := addLayout) (d := D)
    (rs := addWritten vm main x slots) enter size (by decide)
  subst down
  have b0 : StackStage p H addLayout (ScriptStack.ranges (vm + 288) main slots)
      (s.regs 4 - word 1016) (s.regs 14) D I start s.mem (vm + 288) main slots
      [(1016, 8, readLE s.mem (s.regs 4) 8)] 0 xs s.mem :=
    ⟨⟨b.kept, .refl⟩, owned.callee (k := 1016) enter.frame size
      (by unfold Layout.top; dsimp only; omega), holds, fun _ one => one⟩
  -- An error of a pop ends the opcode.
  have fails {l : Fields} {k cost : Nat} {t : State}
      (mem : (1016, 8, readLE s.mem (s.regs 4) 8) ∈ l)
      (place : (k = 73 ∨ k = 165) ∧ t.regs 7 ≠ 0 ∨ k = 119 ∧ t.regs 3 ≠ 0)
      (run : Runs (sigAdd + word k) (s.regs 4 - word 1016) (s.regs 14) t)
      (b : Stage p H addLayout (ScriptStack.ranges (vm + 288) main slots) (s.regs 4 - word 1016)
        (s.regs 14) D I start s.mem l cost t.mem)
      (le : cost ≤ H.charge 24 + (signCost H fee ext annex (addSig xs) + H.charge 9)) :
      Served p lib (fun t => Back s t ∧ t.regs 0 ≠ 0 ∧
        GoEffect p writerAssert H (s.regs 4) (addWritten vm main x slots ++ [(s.regs 4 + 8, 40)])
          (H.charge 24 + (signCost H fee ext annex (addSig xs) + H.charge 9)) s.mem t.mem) t :=
    .block (popFails b.kept mem code user link place run) fun y ⟨run, mem, bad⟩ =>
      have ⟨back, e⟩ := close (mem ▸ b.widen fun _ => ranges_written) run
      .done ⟨back, bad, e.weaken le⟩
  refine .block (begins (vm := vm) b.kept code user (by omega) run at_
    (user.read (place.mono fun _ h => h.1)) fun m k => ?_) fun u ⟨m, k, at1, u0, u3⟩ => ?_
  · rwa [k.frame.read (place.mono fun _ h => h.2)]
  have b1 := b0.turn k
  refine b1.nip at1 pop.stack (by omega) (by decide) u0 (i := 0) (by rw [u3]; decide) (by omega)
    (by simp [Avoid, Layout.top]) (by decide) (fun t key ys eq run popped b2 => ?_)
    fun t eq run fault b2 => ?_
  · obtain rfl := StackMoves.nip_top eq
    refine .block (keeps (q := ⟨key.ptr, word key.cap, 0, 0, vm⟩) (key := key.bytes) b2.stage.kept
      code user (by omega) run popped.ptr popped.size popped.room popped.fine.1)
      fun v ⟨m, k, at2, v0⟩ => ?_
    have b3 := b2.turn k
    refine b3.popParsed at2 pop deep.1 (by decide) v0 lax
      (fun y mem => seen y (.tail _ mem)) (by omega) (by simp [Avoid, Layout.top]) (by decide)
      (fun t num zs eq run parsed b4 => ?_) fun t eq run bad b4 => ?_
    · subst eq
      rcases read : ScriptNum.read false 4 num.bytes with _ | n <;>
        rw [Parsed, read] at parsed
      · refine (fails (by simp) (.inr ⟨rfl, parsed⟩) run b4.stage (by omega)).mono
          fun t ⟨back, bad, e⟩ => ⟨back, ?_, e⟩
        cases zs <;> simp only [addRule, read] <;> exact bad
      refine .block (counts b4.stage.kept code user (by omega) run parsed.1 parsed.2)
        fun z ⟨m, k, at3, z0, z3⟩ => ?_
      have b5 := b4.turn k
      refine b5.nip at3 pop.stack (by omega) (by decide) z0 (i := 0) (by rw [z3]; decide)
        (by omega) (by simp [Avoid, Layout.top]) (by decide) (fun t sig rest eq run popped b6 => ?_)
        fun t eq run fault b6 => ?_
      · obtain rfl := StackMoves.nip_top eq
        change _ + (signCost H fee ext annex sig.bytes + _) ≤ _ at room
        have few := holds.room
        simp only [List.length_cons] at few
        have grown := b6.stage.effect.grown
        have old := tally.callee (k := 1016) (d := D) (top := 1064) enter.frame size
          (by dsimp only; omega)
        have left := grown.room
        have wide := b6.stage.widen (qs := addWritten vm main x slots) fun _ => ranges_written
        refine (settles (q := ⟨key.ptr, word key.cap, sig.ptr, word sig.cap, vm⟩)
          (key := key.bytes) (sig := sig.bytes)
          ⟨wide.rebase, b6.owned, b6.holds, fun _ => ranges_written⟩ run rfl rfl
          (by exact_mod_cast Int.abs_eq_natAbs n ▸ Script.ScriptNum.abs_lt_of_read_eq_some read)
          ⟨popped.ptr, popped.size, popped.room⟩ popped.fine.1 tools code push
          ((seen key (by simp)).slice fun _ => id) ((seen sig (by simp)).slice fun _ => id)
          (fun long nil => zero (by
            have byte := ((seen key (by simp)).1.2 0 (by omega)).1
            rwa [show key.ptr + BitVec.ofNat 64 0 = 0 by rw [show key.ptr = 0 from nil]; rfl]
              at byte))
          (check key (by simp) sig (by simp)) cache tx (old.after grown)
          ((tally_kept b6.stage old far).trans value) sign far
          (b6.stage.effect.cached cached) link (by omega) (by omega) (by omega)).mono
          fun t ⟨l, run, stage, done⟩ => ?_
        have ⟨back, e⟩ := close (wide.join stage) run
        refine ⟨back, ?_, e.weaken (by
          change _ ≤ H.charge 24 + (signCost H fee ext annex sig.bytes + H.charge 9)
          omega)⟩
        simp only [addRule, read, Option.bind_some]
        exact done.before grown
      obtain rfl := StackMoves.nip_empty eq
      exact (fails (by simp) (.inl ⟨.inr rfl, fault.ne_nil⟩) run b6.stage (by omega)).mono
        fun t ⟨back, bad, e⟩ => ⟨back, bad, e⟩
    subst eq
    exact (fails (by simp) (.inr ⟨rfl, bad⟩) run b4 (by omega)).mono
      fun t ⟨back, bad, e⟩ => ⟨back, bad, e⟩
  obtain rfl := StackMoves.nip_empty eq
  exact (fails (by simp) (.inl ⟨.inl rfl, fault.ne_nil⟩) run b2.stage (by omega)).mono
    fun t ⟨back, bad, e⟩ => ⟨back, bad, e⟩

end BtcLean.Impl.ISA.X86.SigAdd
