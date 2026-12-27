import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SigHashesElems
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.AmountRuns
import BtcLean.Impl.ISA.X86.BufferRuns
import BtcLean.Impl.ISA.X86.FrameBeside
import BtcLean.Impl.ISA.X86.FrameMove
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.SegwitNested
import BtcLean.Impl.ISA.X86.TaprootStage
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # The parts of the program that btcd's newTxSigHashes uses on x86-64

  btcd's newTxSigHashes calls five functions that hash parts of a transaction.
  Each writes the parts to a buffer and passes the bytes to Sum256. This module
  lists the linked code, the constants, the facts about the writers and the
  library contracts that they use.
  It also gives the last block of the five functions, which copies the hash from
  the result area of Sum256 to the frame and from there to the caller.

  Checked claims:
  * The parts stay valid for a callee with more inputs.
  * The tactic for the last block closes a goal only with a proof that the
    kernel checks.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

/-- The library serves every allocation of one type for which there is room. -/
def Allocates (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (type : Word × Array (BitVec 8)) (size : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdAMD64NewObjectBase btcdAMD64NewObject I start s →
    s.regs 0 = type.1 → Mapped type.1 type.2 s.mem → Span p.readable type.1 type.2.size →
    H.charge size ≤ H.room s.mem → Answers lib s (GoType.Made p H size s)

/-- The buffer type with its descriptor. -/
abbrev bufferType : Word × Array (BitVec 8) := (GoType.buffer.base, GoType.buffer.image)

/-- The code that the five functions run or enter. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64HashOutputsBase, btcdAMD64HashOutputs),
    (btcdAMD64HashPrevOutsBase, btcdAMD64HashPrevOuts),
    (btcdAMD64HashSequenceBase, btcdAMD64HashSequence),
    (btcdAMD64HashInputAmountsBase, btcdAMD64HashInputAmounts),
    (btcdAMD64HashInputScriptsBase, btcdAMD64HashInputScripts),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut),
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite),
    (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite),
    (btcdAMD64Sha256Base, btcdAMD64Sha256)]

/-- The constants that they or their callees read. -/
def constants : List (Word × Array (BitVec 8)) :=
  [bufferType, (btcdAMD64WriterITabBase, btcdAMD64WriterITab)]

/-- The code, the constants and the services. Each call may use `e` bytes of
stack and takes at most `fee` from the heap. A message has at most `most`
bytes. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (e fee most : Nat) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ constants, Constant p I start t
  /-- The allocator makes buffers. -/
  makes : Allocates p lib H e bufferType 40
  /-- The wire writers append their arguments. -/
  writers : BufferRuns p lib H e most fee I start
  /-- The method Write of the buffer appends its argument. -/
  sums : WriteRuns p lib H e most fee I start
  /-- binary.Write appends an amount. -/
  amounts : AmountRuns p lib H e most fee I start
  /-- Sum256 serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- SHA-256 can hash every such message. -/
  short : most < 2 ^ 61

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g : Word} {A : StackArea}
  {depth e fee cost most k n : Nat} {I J : Word → Prop} {start m : Memory} {s : State}
  {l : Segwit.Fields}

/-- The parts serve a callee with more inputs. -/
theorem Tools.widen (h : Tools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    Tools p lib H (fun x => I x ∨ J x) m e fee most :=
  { h with
    texts := fun t mem => (h.texts t mem).widen f
    constants := fun t mem => (h.constants t mem).widenX86 f
    writers := h.writers.widen (fun _ => .inl) f.same
    sums := h.sums.widen (fun _ => .inl) f.same
    amounts := h.amounts.widen (fun _ => .inl) f.same }

/-- The parts stay valid while the inputs do. -/
theorem Tools.now (h : Tools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    Tools p lib H I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The function asks for a new object of one type. -/
theorem allocate {top : Nat} {area : List (Nat × Nat)} {b : Word} {first : Memory}
    {post : State → Prop} {type : Word × Array (BitVec 8)}
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64NewObjectBase b sp g) l
      cost s) (object : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject))
    (held : Constant p I start type) (makes : Allocates p lib H e type n)
    (deep : 8 + e ≤ depth) (arg : s.regs 0 = type.1) (avoid : Segwit.Avoid l [(0, 8)] top)
    (room : cost + H.charge n ≤ H.room first)
    (next : ∀ t o, t.regs 0 = o → (n % 8 = 0 → o.toNat % 8 = 0) →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, n)] →
      (∀ i, i < n → ¬H.live s.mem (o + word i)) → (∀ i, i < n → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp + word 0, 8)] (H.charge n) s.mem t.mem →
      ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + H.charge n) t →
      Served p lib post t)
    (within : Within [(0, 8)] area := by decide) (high : 8 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.locals.frame
  have grown := h.locals.effect.grown
  refine (makes I start s (h.run.enter frame object deep (by omega)) arg (held.now frame) held.1
    (by have := grown.room; omega)).run
    fun t ⟨ret, align, read, write, free, live, zero, effect⟩ => ?_
  have effect := h.run.effect (qs := []) frame (by omega) effect
  refine next t _ rfl align (fun r mem => ?_) free zero effect ⟨h.run.back ret, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨.fresh frame read write free live, fun i hi was => free i hi (grown.live _ was)⟩
  exact h.locals.step (os := []) (rs := [(0, 8)]) effect (fun _ no => by cases no) avoid
    within fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact high

/-- The bytes of a buffer are a slice for a callee. -/
theorem contents {top : Nat} {o ptr cap : Word} {msg : List UInt8} {first : Memory}
    (h : GoBuffer p H ⟨sp, depth, top⟩ I first o ptr cap msg m) :
    Source p H ⟨sp, depth, top⟩ m ptr msg.length := by
  have fits := h.holds.fits
  have cut {P : Word → Prop} (h : Span P ptr cap.toNat) : Span P ptr msg.length :=
    ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
  exact ⟨cut h.data.read, cut h.data.safe, cut h.data.off⟩

/-- The offset of a row of eight bytes. -/
theorem eightfold (k : Nat) : word k <<< 3 = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The signed test of a loop counter. -/
theorem counter {c : Word} (few : c.toNat < 2 ^ 63) (le : k ≤ c.toNat) :
    (word k).toInt < c.toInt ↔ k < c.toNat := by
  have wk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The bounds check of an index. -/
theorem bounded {c : Word} (lt : k < c.toNat) :
    (!(decide (c.toNat < (word k).toNat) || c == word k)) = true := by
  have wk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have ne : c ≠ word k := fun h => by rw [h, wk] at lt; omega
  rw [wk, beq_eq_false_iff_ne.mpr ne, decide_eq_false (by omega)]
  rfl

/-- An unsigned test finds no word below zero. -/
theorem zeroFirst (x : Word) :
    ¬(!(decide ((0 : Word).toNat < x.toNat) || (0 : Word) == x)) = true := by
  by_cases zero : x = 0
  · subst zero
    decide
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun h => zero (BitVec.eq_of_toNat_eq h)
  simp [pos]

/-- The words of a hash at the stack pointer are known words of the frame. -/
theorem lower {top : Nat} {area : List (Nat × Nat)} {c : State → Prop}
    (h : ReadyIn top area p H sp g depth I start start c l cost s) (fits : 32 ≤ top) :
    ReadyIn top area p H sp g depth I start start c (copied 0 s.mem sp ++ l) cost s :=
  { h with
    locals := { h.locals with
      holds := fun f mem => by
        rcases List.mem_append.mp mem with mem | mem
        · have zero : sp + word 0 = sp := BitVec.add_zero _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl
          · exact congrArg (readLE s.mem · 8) zero
          all_goals rfl
        exact h.locals.holds f mem
      inside := fun f mem => by
        rcases List.mem_append.mp mem with mem | mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        exact h.locals.inside f mem } }

/-- Run the last block of a function that returns the hash at its stack pointer.
`ret` is the return address. The numbers are the offsets of the copy, of the
result and of the return address, and the size of the frame. -/
macro "copy_hash " s:ident sp:ident user:ident code:ident h:ident canonical:ident
    ret:ident i:num o:num link:num top:num : tactic =>
  `(tactic|
    (have h := lower $h (by decide)
     have run := h.run
     refine from_pc run.pc ?_
     have text := ($code).now h.locals.frame
     have ex := ($code).1
     dsimp only at text ex
     x86_block text
     simp only [zeroAdd, addZero, run.stack]
     refine ⟨by simpa [word] using (view $user (o := 0) (n := 16) h.locals.frame
       (by change _ ≤ $top; decide)), putWords $user h.locals $code $i (of_decide_eq_true rfl)
         (by decide) fun m0 seat _ text => ?_⟩
     have n2 := seat.holds (16, 8, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
     have n3 := seat.holds (24, 8, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
     x86_block text
     simp only [zeroAdd]
     rw [show readLE m0 ($sp + 16) 8 = _ from n2, show readLE m0 ($sp + (16 + 8)) 8 = _ from n3]
     refine ⟨view $user seat.frame (by change _ ≤ $top; decide), putWords $user seat $code
       ($i + 16) (of_decide_eq_true rfl) (by decide) fun m1 seat _ text => ?_⟩
     have c0 := seat.holds ($i, 8, _) (.tail _ (.tail _ (.head _)))
     have c1 := seat.holds ($i + 8, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
     x86_block text
     simp only [zeroAdd, addZero, run.stack]
     rw [show readLE m1 ($sp + $i) 8 = _ from c0,
       show readLE m1 ($sp + ($i + 8)) 8 = _ from c1]
     refine ⟨view $user seat.frame (by change _ ≤ $top; decide), putWords $user seat $code $o
       (of_decide_eq_true rfl) (by decide) fun m2 seat _ text => ?_⟩
     have c2 := seat.holds ($i + 16, 8, _) (.tail _ (.tail _ (.head _)))
     have c3 := seat.holds ($i + 24, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
     x86_block text
     simp only [zeroAdd]
     rw [show readLE m2 ($sp + ($i + 16)) 8 = _ from c2,
       show readLE m2 ($sp + ($i + (16 + 8))) 8 = _ from c3]
     refine ⟨view $user seat.frame (by change _ ≤ $top; decide), putWords $user seat $code
       ($o + 16) (of_decide_eq_true rfl) (by decide) fun m3 seat _ text => ?_⟩
     have back : readLE m3 ($sp + $link) 8 = $ret := seat.holds ($link, 8, _) (by simp)
     have g0 := view $user (o := $link - 8) (n := 8) seat.frame (by change _ ≤ $top; decide)
     have g1 := view $user (o := $link) (n := 8) seat.frame (by change _ ≤ $top; decide)
     have done : ShaReply.argument m3 ($sp + word $o) 32 =
         ShaReply.argument ($s).mem $sp 32 := copied_halves (o := $o) seat.holds
     have seat := seat.forget (List.forall_mem_nil _)
     clear c0 c1 c2 c3 n2 n3
     x86_block text
     simp only [zeroAdd, run.stack]
     exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt $canonical,
       ⟨back, rfl, run.thread, run.low, run.high⟩, done, seat⟩))

end BtcLean.Impl.ISA.X86.SigHashes
