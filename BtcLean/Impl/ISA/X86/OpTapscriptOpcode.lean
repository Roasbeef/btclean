import BtcLean.Impl.ISA.TapscriptKept
import BtcLean.Impl.ISA.X86.OpCheckSigImageNow
import BtcLean.Impl.ISA.X86.OpCheckSigPops
import BtcLean.Impl.ISA.X86.OpTapscriptPush
import BtcLean.Impl.ISA.X86.OpTapscriptRun

/-!
  # btcd's CHECKSIG opcode in tapscript from its entry to its return on x86-64

  This joins the two pops, the signature check and the push of the answer. The
  stack may hold any items below the signature and the key.

  Checked claims:
  * Every run from the entry returns. If the check has an answer, the opcode
    returns nil and the answer replaces the signature and the key on the stack.
    In every other case the opcode returns an error.
  * Apart from the runtime only the length of the stack, the slot of the answer
    and the budget of the input change.
  * Both claims hold with every signature cache whose contract the caller gives.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (Budget TapscriptCheck accepts discourages remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig
open BtcLean.Impl.ISA.X86.SigParse (Args)
open BtcLean.Impl.ISA.X86.Taproot (CallTools signCost)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm main sp g link x sc : Word}
  {D d e fee most n cap cost : Nat} {I : Word → Prop} {start first m heap : Memory} {q : Args}
  {sig key : List UInt8} {s t : State} {ctx : SpendContext} {annex : Option (List UInt8)}
  {ext : ScriptPathExtension} {w : BitVec 32} {l : Fields} {answer : Option Bool}

/-- The slice header at `slot` is the item that Script pushes for `bit`. The byte of a true
answer lies in a new object. -/
def Placed (p : Permissions) (H : GoHeap) (bit : Bool) (slot : Word) (m heap : Memory) : Prop :=
  ∃ ptr, RV64.NewEngine.SliceAt heap slot ptr (word bit.toNat) (word bit.toNat) ∧
    (bit = true → New p H ptr 1 m heap ∧ Stored ptr [1] heap)

/-- What the opcode returns. The stack had `n` items below the signature and the key, and `x`
points to the context of the script path. -/
def TapReturned (p : Permissions) (H : GoHeap) (vm main x : Word) (n : Nat) (left : BitVec 32)
    (answer : Option Bool) (s t : State) : Prop :=
  match answer with
  | some bit => t.regs 0 = 0 ∧ readLE t.mem (vm + 296) 8 = word (n + 1) ∧
      Placed p H bit (main + word (24 * n)) s.mem t.mem ∧
      readLE t.mem (x + 60) 4 = left.zeroExtend 64
  | none => t.regs 0 ≠ 0

/-- The places outside its frame that the opcode writes: the length of the stack, the slot of
the result and the budget. -/
abbrev tapWritten (vm main x : Word) (n : Nat) : List (Word × Nat) :=
  [(vm + 296, 8), (main + word (24 * n), 24), (x + 60, 4)]

/-- A check has an answer only if the budget is sufficient. -/
theorem answered_enough {weight : Int} {policy accepted bit : Bool}
    (h : tapscriptCheck weight policy accepted sig key = some bit) : sig = [] ∨ 50 ≤ weight := by
  by_contra! no
  unfold tapscriptCheck at h
  rw [ite_eq_left ⟨no.1, by omega⟩] at h
  cases h

/-- The frame of the opcode in terms of the tapscript modules. -/
theorem locals_of (h : Kept p H layout sp g D I start m l cost heap)
    (cached : writerAssert.Cached p H m) :
    GoLocals writerAssert p H ⟨sp, D, 1104⟩ g I heap heap opArea l 0 heap where
  frame := h.frame.rebase
  effect := .refl
  holds := h.holds
  inside := h.inside
  cached := h.effect.cached cached

/-- The frame of the opcode after the check. -/
theorem kept_of (h : GoLocals writerAssert p H ⟨sp, D, 1104⟩ g I start first opArea l cost heap)
    (before : GoFrame p H ⟨sp, D, 1104⟩ g I m start) :
    Kept p H layout sp g D I m first l cost heap where
  frame := { h.frame with
    bound := before.bound
    mark := before.mark
    same := fun x mem => (h.frame.same x mem).trans (before.same x mem) }
  effect := h.effect.mono fun r mem => by
    simp only [opArea, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 1056), .head _, 0, rfl, le_rfl⟩
    exact ⟨_, .tail _ (.head _), .refl _⟩
  holds := h.holds
  inside := h.inside

/-- Every run of opcodeCheckSig in a tapscript returns the answer of the BIP342 rule for one
signature check. The inputs must not depend on the places that the opcode changes. -/
theorem opcode_tap
    (enter : GoEnter p H (1056 + D) 48 here btcdAMD64OpcodeCheckSig I start s)
    (image : Image p I start) (makes : GoType.Makes p lib H d)
    (tools : CallTools p lib H (D - 496) I start e fee most)
    (deep : (144 ≤ D ∧ 8 + d ≤ D) ∧ 16 ≤ e ∧ e + 608 ≤ D) (at_ : s.regs 6 = q.vm)
    (items : Items p H ⟨s.regs 4, 1056 + D, 48⟩ I s.mem q.vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (q.vm + 296) 8 = word (n + 2))
    (upper : Source p H ⟨s.regs 4, 1056 + D, 48⟩ s.mem (main + word (24 * (n + 1))) 24)
    (keyAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * (n + 1))) q.key (word key.length)
      q.keyCap)
    (sigAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (tx : Spend.TxRead.Spans (fun x => p.readable x ∧ I x) start (q.vm + 8))
    (tally : GoOwned p H ⟨s.regs 4, 1056 + D, 48⟩ I (x + 60) 4 s.mem)
    (value : readLE s.mem (x + 60) 4 = w.zeroExtend 64) (sign : 0 ≤ w.toInt)
    (far : DisjointRead (x + 60) 4 (q.vm + 288) 24 ∧
      DisjointRead (x + 60) 4 (main + word (24 * n)) 24)
    (cached : writerAssert.Cached p H s.mem)
    (room : signCost H fee ext annex sig + H.charge 1 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      TapReturned p H q.vm main x n (remaining w sig)
        (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
          key) s t ∧
      GoEffect p writerAssert H (s.regs 4) (tapWritten q.vm main x n ++ [(s.regs 4 + 8, 40)])
        (signCost H fee ext annex sig + H.charge 1) s.mem t.mem) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64OpcodeCheckSig) (by simp [texts])
  have nip := image.code (btcdAMD64NipNBase, btcdAMD64NipN) (by simp [texts])
  have make := image.driver (btcdAMD64NewObjectBase, btcdAMD64NewObject)
    (by simp [HashDriver.texts])
  have type := image.data (GoType.one.base, GoType.one.image) (by simp [tables])
  have held := enter.frame.held
  have fits : layout.top ≤ 1056 + 48 := by decide
  have link := enter.canonical
  -- The three places outside the frame.
  have mine : (q.vm + 296, 8) ∈ tapWritten q.vm main x n ∧
      (main + word (24 * n), 24) ∈ tapWritten q.vm main x n ∧
      (x + 60, 4) ∈ tapWritten q.vm main x n :=
    ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))⟩
  have near (off k : Nat) (inner : off + k ≤ 24) :
      DisjointRead (x + 60) 4 (q.vm + word (288 + off)) k := by
    have := far.1.field off k inner
    rwa [BitVec.add_assoc, show (288 : Word) + word off = word (288 + off) from
      (BitVec.ofNat_add 288 off).symm] at this
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := D)
    (rs := tapWritten q.vm main x n) enter le_rfl (by decide)
  subst down
  have b : Stage p H layout [(q.vm + 296, 8)] _ _ D I start s.mem _ 0 s.mem := ⟨b.kept, .refl⟩
  have engine : UserSpan p.readable q.vm 1 := by
    simpa using (user.read (check.flags.mono fun _ h => h.1)).field 0 1 (by decide)
  have tally : GoOwned p H ⟨s.regs 4 - word 1056, D, layout.top⟩ I (x + 60) 4 s.mem :=
    tally.callee (k := 1056) enter.frame le_rfl fits
  refine .block (pops b (.head _) code nip user deep.1.1 run at_ engine
    (items.within (k := 1056) enter.frame le_rfl fits) more size
    (upper.callee (k := 1056) held le_rfl fits) keyAt sigAt)
    fun t ⟨entry, b, items, count⟩ => ?_
  -- The check starts with the budget that the opcode found.
  have frame := b.kept.frame
  have same : ∀ y, I y → t.mem y = start y := frame.same
  have both : ∀ y, p.readable y ∧ I y → t.mem y = start y := fun y h => same y h.2
  have grown := b.effect.grown
  have value : readLE t.mem (x + 60) 4 = w.zeroExtend 64 := by
    refine (b.effect.read tally.safe fun r one => ?_).trans value
    rcases List.mem_append.mp one with one | one
    · obtain rfl := List.mem_singleton.mp one
      exact (near 8 8 (by decide)).flip
    exact b.kept.clear (.owned tally) r one
  have tally := tally.after grown
  have budget : Budget p H ⟨s.regs 4 - word 1056, D, 1104⟩ I t.mem x w := .of_owned tally value sign
  have left := grown.room
  refine (tapscriptRun entry (locals_of b.kept (b.effect.cached cached)) (tools.now frame)
    ((image.now frame fun _ => id).code (here, btcdAMD64OpcodeCheckSig) (by simp [texts]))
    (keys.kept both fun _ => id) (sigs.kept both fun _ => id) full
    (check.kept tx same fun _ => id) (cache.now (fun _ => id) same) budget link deep.2
    (by omega)).bind fun u ⟨done, next⟩ => ?_
  rw [Taproot.discourages_kept check.flags both] at done
  -- The frame after the check.
  have charge := budget.charges (C := writerAssert) (sig := sig)
  have c := ((b.widen (qs := tapWritten q.vm main x n) fun r one => by
    rw [List.mem_singleton.mp one]
    exact mine.1).step charge (fun r one => by rw [List.mem_singleton.mp one]; exact mine.2.2)
      fun r one => by rw [List.mem_singleton.mp one]; exact tally).turn (kept_of done.2 frame)
  have count := (charge.read items.count.safe
    fun r one => by rw [List.mem_singleton.mp one]; exact near 8 8 (by decide)).trans count
  have ⟨items, still⟩ := (items.after charge
    (fun r one => by rw [List.mem_singleton.mp one]; exact near 0 8 (by decide))
    fun r one => by rw [List.mem_singleton.mp one]; exact near 16 8 (by decide)).kept
      (kept_of done.2 frame)
  have count := still.trans count
  have tally := (tally.after charge.grown).after done.2.effect.grown
  have spent := c.effect.grown.room
  -- The answer goes on the stack, and the budget stays.
  have pushed {bit : Bool} {v : State} {more : Nat} (enough : sig = [] ∨ 50 ≤ w.toInt)
      (run : Runs (readLE s.mem (s.regs 4) 8) (s.regs 4 - word 1056 + word 1064) (s.regs 14) v)
      (nil : v.regs 0 = 0)
      (after : Stage p H layout (written q.vm main n) (s.regs 4 - word 1056) (s.regs 14) D I start
        u.mem [] more v.mem) (few : more ≤ H.charge 1)
      (size : readLE v.mem (q.vm + 296) 8 = word (n + 1))
      (item : Placed p H bit (main + word (24 * n)) u.mem v.mem) :
      Back s v ∧ TapReturned p H q.vm main x n (remaining w sig) (some bit) s v ∧
        GoEffect p writerAssert H (s.regs 4) (tapWritten q.vm main x n ++ [(s.regs 4 + 8, 40)])
          (signCost H fee ext annex sig + H.charge 1) s.mem v.mem := by
    have ⟨back, effect⟩ := close (c.join (after.widen fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact mine.1
      exact mine.2.1)) run
    refine ⟨back, ⟨nil, size, ?_, ?_⟩, effect.weaken (by omega)⟩
    · obtain ⟨ptr, header, one⟩ := item
      exact ⟨ptr, header, fun yes => ⟨(one yes).1.before c.effect.grown, (one yes).2⟩⟩
    refine (after.effect.read tally.safe fun r one => ?_).trans (next enough).value
    rcases List.mem_append.mp one with one | one
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact (near 8 8 (by decide)).flip
      exact far.2.flip
    exact after.kept.clear (.owned (tally.after after.effect.grown)) r one
  have fresh : Stage p H layout (written q.vm main n) (s.regs 4 - word 1056) (s.regs 14) D I start
      u.mem (kept q (readLE s.mem (s.regs 4) 8) sig) 0 u.mem := ⟨c.kept, .refl⟩
  generalize answer : tapscriptCheck w.toInt (discourages start q.vm)
    (accepts ctx annex key sig (some ext)) sig key = out at done ⊢
  match out, done with
  | none, done =>
    have ⟨back, effect⟩ := close c done.1.1
    exact .done ⟨back, done.1.2, effect.weaken (by omega)⟩
  | some false, done =>
    refine Served.block (pushEmpty fresh (by simp) code user link image.opcodes done.1.1 done.1.2
      items count ⟨.head _, .tail _ (.head _)⟩)
      fun v ⟨run, v0, _, after, size, ptr, item⟩ => .done ?_
    exact pushed (answered_enough answer) run v0 after (Nat.zero_le _) size ⟨ptr, item, nofun⟩
  | some true, done =>
    refine (push_run (flags := ⟨false, false, false, false, false, false, false⟩) (bit := true)
      (fresh.forget (by simp)) (.inl done.1) code user make type makes image.opcodes deep.1.2 link
      items count nofun nofun (by omega)).bind
      fun v ⟨run, v0, _, after, size, ptr, header, new, stored⟩ => .done ?_
    exact pushed (answered_enough answer) run v0 after (by omega) size
      ⟨ptr, header, fun _ => ⟨new, stored⟩⟩

end BtcLean.Impl.ISA.X86.OpTapscript
