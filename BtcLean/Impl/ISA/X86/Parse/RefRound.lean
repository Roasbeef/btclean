import BtcLean.Impl.ISA.RV64.Parse.TxTakes
import BtcLean.Impl.ISA.X86.Parse.ReadTx
import BtcLean.Impl.ISA.X86.Parse.RefRegs
import BtcLean.Impl.ISA.X86.Parse.RefsAt
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # One round of the loop over shared pointers on x86-64

  The reader puts an empty shared pointer at the end of the vector and reads a
  transaction into it.

  Checked claims:
  * `refRound`: one round appends the shared pointer of the next transaction, or
    the function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt PairAt WitnessAllowed refLayout Made
  scriptRoom cost tx_takes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e : Word}
  {size n goal : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word} {g : Flags}

/-- What one round of the loop has done. The new record is at `e`. -/
def RefDone (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (∃ x rest', Codec.decode rest = some (x, rest') ∧ rest'.length + 10 ≤ rest.length ∧
    t.pc = coreAMD64ReadTxsBase + 266#64 ∧ t.fsBase = fs ∧ RefRegs r h n goal t.regs ∧
    ParseHost p lib H fs kind v t.mem ∧ StreamAt (user p) H a b size rest' t.mem ∧
    Since H [] [(a, 32), (h + 8#64, 8), (e, 16), (r 4 - 5016#64, 4952)]
      (3 * (rest.length - rest'.length)) heap t.mem ∧
    readLE t.mem (h + 8#64) 8 = e + 16#64 ∧ Made H refLayout (H.taken heap) e x t.mem) ∨
  (Codec.decode (α := Tx) rest = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem refRound (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 5016 5024 24)
    (spot : RowSpot H r a b h size 5016 5024 16 e heap)
    (stackTaken : H.Owned heap (r 4 - 5016#64) 5024) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (allow : WitnessAllowed (user p) (r 7) heap)
    (left : Room H heap (3 * rest.length + 100 + scriptRoom)) (regs : RefRegs r h n goal u)
    (u3 : u 3 = e) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 240#64, u, g, heap, fs⟩
      (RefDone p lib H fs kind v r a b h e size n goal rest heap) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  obtain ⟨f, ptr, given, yes⟩ := allow.flag
  clear allow
  have ⟨flagShown, flagFixed⟩ := given
  have row1 := apart_fixed given.2 rowOwned.write Part.refl Part.refl
  have header1 := apart_fixed given.2 object.write Part.refl Part.refl
  have stack1 := apart_fixed given.2 stack.write Part.refl Part.refl
  have code' := code .readTxs
  x_run code'
  refine leads_pause (known := fun out => Changes [(e, 16), (h + 8#64, 8), (r 4 - 96#64, 8)] heap
    out ∧ readLE out (e + 8#64) 8 = 0#64 ∧ readLE out (h + 8#64) 8 = e + 16#64 ∧
    readLE out (r 4 - 96#64) 8 = 2047674#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, empty, last1, back, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using ⟨rowTaken, taken_part headerTaken (b := h + 8#64) (k := 8) (by region),
      taken_part stackTaken (b := r 4 - 96#64) (k := 8) (by region)⟩)
  have taken1 := step1.owned stackTaken
  have low : Part (r 4 - 5016#64, 4928) (r 4 - 5016#64, 5024) := by region
  have feed1 := feed.since step1 (by simpa using ⟨offStream, by region, by region⟩)
    (by simpa using ⟨offBytes, by region, by region⟩)
  have pair1 := PairAt.since ⟨pairShown, pairTaken, target⟩ step1
    (by simpa using ⟨offPair, by region, by region⟩)
  have ptr1 : readLE m1 (r 7) 8 = f := by
    have same := step1.copy (taken_part pairTaken (b := r 7) (k := 8) (by region))
      (by simpa using ⟨by region, by region, by region⟩)
    x_fact
  have yes1 : readLE m1 f 1 = 1#64 := by x_fact
  have allow1 : WitnessAllowed (user p) (r 7) m1 := ⟨f, ptr1, given, yes1⟩
  have call (w : Nat → Word) (w4 : w 4 = r 4 - 96#64) (w6 : w 6 = e) (w7 : w 7 = r 7)
      (kept : Keeps saved w u) (dfw : Forward w) : Leads p lib ⟨coreAMD64ReadTxBase, w, g, m1, fs⟩
      (RefDone p lib H fs kind v r a b h e size n goal rest heap) := by
    have spare : w 4 - 4920#64 = r 4 - 5016#64 := by rw [w4]; bv_omega
    have site' : TxSite p w (readLE m1 (w 4) 8) a b size := by
      constructor
      · rw [w4, back]
        unfold Canonical
        decide
      · rw [spare]; region
      · rw [w6]; exact rowOwned
      all_goals simp only [spare, w6, w7]
      · exact one.mono low
      · exact two.mono low
      · exact offStack.symm.mono low
      · exact four.mono low
      · exact offStream
      · exact offBytes
      · exact offPair
      · exact eight
    have owns' : ReaderOwns H w a b (w 6) size 4920 4928 16 m1 := by
      constructor
      · rw [spare]; exact taken_part taken1 low
      · rw [w6]; exact step1.owned rowTaken
      · exact feed1.objectTaken
      · exact feed1.dataTaken
      · rw [w7]; exact pair1.taken
    have more : ∀ y, H.taken heap y → H.taken m1 y := fun y own =>
      step1.used y own (by simp [Outside])
    x_read (leads_readTx env site' owns' feed1 (by rw [w7]; exact pair1) (by rw [w7]; exact allow1)
        dfw (by rw [w6]; exact empty) (left.still step1))
      or (fun none _ thrown => .inr ⟨none, thrown⟩)
      with x rest' q m2 found less same step2 feed2 made
    have all := (step1.parts (T := [(a, 32), (h + 8#64, 8), (e, 16), (r 4 - 5016#64, 4952)])
      (by simpa using ⟨.inr (.inr (.inl .refl)), .inr (.inl .refl),
        .inr (.inr (.inr (by region)))⟩)).inside step2
      (by
        rw [w6, show w 4 + 18446744073709546696#64 = r 4 - 5016#64 by rw [w4]; bv_omega]
        simpa [Covered] using ⟨.inl .refl, .inr (.inr (.inl .refl)),
          .inr (.inr (.inr (by region)))⟩)
    have last2 : readLE m2 (h + 8#64) 8 = e + 16#64 := by
      have same := step2.copy (step1.owned (taken_part headerTaken (b := h + 8#64) (k := 8)
        (by region))) (by
          rw [w6, show w 4 + 18446744073709546696#64 = r 4 - 5016#64 by rw [w4]; bv_omega]
          simpa using ⟨by region, by region, by region⟩)
      x_fact
    try rw [w6] at made
    have q4 : q 4 = w 4 + 8#64 := by assumption
    have held : Keeps saved q w := by assumption
    have regs' : RefRegs r h n goal q := by
      refine ⟨by rw [q4, w4]; bv_omega, ?_, ?_, ?_, ?_, by assumption⟩
      · rw [held 12 (by decide), kept 12 (by decide), u12]
      · rw [held 14 (by decide), kept 14 (by decide), u14]
      · rw [held 5 (by decide), kept 5 (by decide), u5]
      · rw [held 13 (by decide), kept 13 (by decide), u13]
    exact .done (.inl ⟨x, rest', found, tx_takes found, rfl, rfl, regs', env, feed2,
      all.less (by unfold cost; omega), last2, made.away more⟩)
  refine call _ (by x_fact) (by x_fact) (by x_fact) (by x_keeps) (by x_fact)

end BtcLean.Impl.ISA.X86.Parse
