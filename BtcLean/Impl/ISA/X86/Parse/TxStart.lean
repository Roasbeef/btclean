import BtcLean.Impl.ISA.RV64.Parse.ReadScript
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow
import BtcLean.Impl.ISA.RV64.Parse.StreamRead
import BtcLean.Impl.ISA.RV64.Parse.WitnessAllowed
import BtcLean.Impl.ISA.RV64.Parse.WordRead
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.StreamRead
import BtcLean.Impl.ISA.X86.Parse.TxMid

/-!
  # The start of Core's reader of a transaction on x86-64

  The reader allocates the shared block, reads the version and leaves two empty
  vectors on its stack.

  Checked claims:
  * `txStart`: from its entry the reader reaches the call for the inputs with the
    version read, or throws when fewer than four bytes are left.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice changes_copy changes_parts
  part_slice shown_slice)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt PairAt WitnessAllowed RowBlock scriptRoom
  streamLimit word32_none word32_some takeBytes_none takeBytes_some grant_parts)
open BtcLean.Impl.ISA (units)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The reader has read the version, and the two vectors on its stack are
empty. -/
structure TxOpen (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H fs kind v l r m a b size q ver c rest heap
  /-- The shared block. -/
  object : RowBlock H m q 144 heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 312#64
  /-- The parameter for witnesses. -/
  u3 : u 3 = 1#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The empty vector of inputs. -/
  ins : readLE heap (r 4 - 120#64) 8 = 0#64 ∧ readLE heap (r 4 - 112#64) 8 = 0#64 ∧
    readLE heap (r 4 - 104#64) 8 = 0#64
  /-- The empty vector of outputs. -/
  outs : readLE heap (r 4 - 96#64) 8 = 0#64 ∧ readLE heap (r 4 - 88#64) 8 = 0#64 ∧
    readLE heap (r 4 - 80#64) 8 = 0#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The code in front of the call for the inputs. -/
theorem txStart (site : TxSite p r (readLE m (r 4) 8) a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (env : ParseHost p lib H fs kind v m) (feed : StreamAt (user p) H a b size bs m)
    (pair : PairAt (user p) H (r 7) a m) (allow : WitnessAllowed (user p) (r 7) m)
    (df : Forward r) (room : Room H m (3 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadTxBase, r, f, m, fs⟩ fun t =>
      (∃ q ver rest, Codec.decode bs = some (ver, rest) ∧ rest.length + 4 = bs.length ∧
        t.pc = coreAMD64ReadTxBase + 393#64 ∧ t.fsBase = fs ∧
        TxOpen p lib H fs kind v (readLE m (r 4) 8) r m a b size q ver 1 rest t.regs t.mem) ∨
      (Codec.decode (α := UInt32) bs = none ∧ Thrown t) := by
  have ⟨host, fail, heaps, code, known, _, counts, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨_, value⟩ := known
  obtain ⟨w, ptr, given, one'⟩ := allow.flag
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v (readLE m (r 4) 8) heap ∧
    Changes [(r 4 - 320#64, 320)] m heap ∧ readLE heap (r 4 - 304#64) 8 = r 7 ∧
    readLE heap (r 4 - 232#64) 8 = r 6 ∧ readLE heap w 1 = 1#64 ∧
    readLE heap (r 4 - 320#64) 8 = 2142959#64 ∧
    ParseHost p lib H fs kind v heap)
    ⟨by constructor <;> x_fact, by region, by x_fact, by x_fact, (by
      have : Apart (r 4 - 4920#64, 4928) (w, 1) :=
        (apart_fixed given.2 stack.write Part.refl Part.refl)
      have : Apart (r 4 - 320#64, 320) (w, 1) := this.mono (by region)
      x_fact), by x_fact, env⟩
    fun m0 ⟨frame, changes, argument, there, flag0, back0, env⟩ => ?_
  have code' := env.code .readTx
  have spills : H.Owned m (r 4 - 320#64) 320 := taken_part owns.stack (by region)
  have now := Since.changes (H := H) changes (by simpa using spills)
  x_heap (leads_new (n := 144) env.heaps (some := by decide) (small := by decide)
    (room := (room.still now).less (by unfold units scriptRoom; omega))) with q m1 same keeps grant
  have grant0 := grant
  have now : Since H [] [(r 4 - 4920#64, 4920)] 0 m m0 := now.parts (by simpa using by region)
  have block := RowBlock.granted (fun x own => user_low own) now grant0 (by decide)
  have step := Since.grant grant
  have both : Since H [] [(r 4 - 4920#64, 4920)] 1 m m1 :=
    (now.inside step (by simpa [Covered] using by region)).less (by decide)
  have saved := step.copy (taken_part (now.owned owns.stack) (b := r 4 - 312#64) (k := 320)
    (by region)) (by simpa using by region)
  have argument := both.copy owns.pair (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact four.mono (show Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) by region))
  have ptr1 : readLE m1 (r 7) 8 = w := by x_fact
  have target1 : readLE m1 (r 7 + 8#64) 8 = a := by x_fact
  have flag1 : readLE m1 w 1 = 1#64 := (given.first same 1 (by decide)).trans flag0
  have flagSpan : Span (reads p) w 1 := given.1.read
  have first : Span (reads p) (r 7) 8 := by
    simpa using (shown_slice (o := 0) (k := 8) pairShown (by decide)).read
  have second : Span (reads p) (r 7 + 8#64) 8 :=
    (shown_slice (o := 8) (k := 8) pairShown (by decide)).read
  have objectOwned : Owned (reads p) (writes p) 8 (q 0, 144) := block.owned
  have o0 : Span (writes p) (q 0) 8 := by region
  have o8 : Span (writes p) (q 0 + 8#64) 8 := by region
  have countsSpan : Span (reads p) 12406520#64 8 := counts.shown.read
  have countsValue1 : readLE m1 12406520#64 8 = 4294967297#64 := env.counts.value
  have offPair := block.apart owns.pair
  have offStack := block.apart owns.stack
  have offStream := block.apart owns.stream
  have offBytes := block.apart owns.bytes
  have flagBlock : Apart (q 0, 144) (w, 1) :=
    apart_fixed given.2 objectOwned.write Part.refl Part.refl
  have flagStack : Apart (r 4 - 4920#64, 4928) (w, 1) :=
    apart_fixed given.2 site.stack.write Part.refl Part.refl
  x_run code'
  refine leads_pause (known := fun heap => Changes [(q 0, 144), (r 4 - 320#64, 320)] m1 heap ∧
    ReaderFrame r v (readLE m (r 4) 8) heap ∧ readLE heap (r 4 - 304#64) 8 = r 7 ∧
    readLE heap (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE heap (r 4 - 248#64) 8 = r 4 - 120#64 ∧
    readLE heap (r 4 - 240#64) 8 = q 0 ∧ readLE heap (r 4 - 232#64) 8 = r 6 ∧
    (readLE heap (r 4 - 120#64) 8 = 0#64 ∧ readLE heap (r 4 - 112#64) 8 = 0#64 ∧
      readLE heap (r 4 - 104#64) 8 = 0#64) ∧
    (readLE heap (r 4 - 96#64) 8 = 0#64 ∧ readLE heap (r 4 - 88#64) 8 = 0#64 ∧
      readLE heap (r 4 - 80#64) 8 = 0#64) ∧
    readLE heap (r 4 - 320#64) 8 = 2143070#64 ∧ ParseHost p lib H fs kind v heap)
    ⟨by region, by
      have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
      constructor <;> x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      ⟨by x_fact, by x_fact, by x_fact⟩, ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, env⟩
    fun m2 ⟨stores, frame, argument, outPlace, inPlace, here, there, ins, outs, back1, env⟩ => ?_
  have low1 : H.Owned m1 (r 4 - 4920#64) 4928 := both.owned owns.stack
  have taken1 : H.Owned m1 (q 0) 144 := block.taken
  have step2 := Since.changes (H := H) stores
    (by simpa using ⟨taken1, taken_part low1 (b := r 4 - 320#64) (k := 320) (by region)⟩)
  have low2 := step2.owned low1
  have feed1 := (feed.since both (fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact one.mono (show Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) by region))
    (fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact two.mono (show Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) by region))).since step2
    (by simpa using ⟨offStream, by region⟩) (by simpa using ⟨offBytes, by region⟩)
  have left : Room H m2 (3 * bs.length + 98 + scriptRoom) :=
    (((room.still now).less (show units 144 + (3 * bs.length + 98 + scriptRoom) ≤
      3 * bs.length + 100 + scriptRoom by unfold units; omega)).after step (Nat.le_refl _)).still
      step2
  x_read (leads_streamRead (n := 4) (d := r 4 + 18446744073709551428#64) (host := env.host)
      (fail := env.fail) (code := env.code) (feed := feed1)
      (stackTaken := taken_part low2 (by x_side)) (dstTaken := taken_part low2 (by region))
      (room := left.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inr ⟨word32_none (takeBytes_none none), thrown⟩)
    with x rest q2 m3 found less same2 step3 feed2 text
  obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
  obtain ⟨ver, decoded, value'⟩ := word32_some enough
  have version := value' _ _ text
  have locals := step3.copy (taken_part low2 (b := r 4 - 180#64) (k := 188) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have spilled := step3.copy (taken_part low2 (b := r 4 - 312#64) (k := 120) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have ⟨ins1, ins2, ins3⟩ := ins
  have ⟨outs1, outs2, outs3⟩ := outs
  have begins : readLE m3 (r 4 - 120#64) 8 = 0#64 := by x_fact
  have ends : readLE m3 (r 4 - 112#64) 8 = 0#64 := by x_fact
  have begins' : readLE m3 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have ends' : readLE m3 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have code' := env.code .readTx
  x_run code' 393
  x_run code' 393
  refine leads_pause (known := fun out => Changes [(r 4 - 72#64, 4)] m3 out ∧
    readLE out (r 4 - 72#64) 4 = ver.toBitVec.setWidth 64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact; bv_omega, env⟩ fun m4 ⟨last, versioned, env⟩ => ?_
  have low3 := step3.owned low2
  have step4 := Since.changes (H := H) last
    (by simpa using taken_part low3 (b := r 4 - 72#64) (k := 4) (by region))
  have tail := step4.copy (taken_part low3 (b := r 4 - 64#64) (k := 72) (by region))
    (by simpa using by region)
  have back := step4.copy (taken_part low3 (b := r 4 - 312#64) (k := 240) (by region))
    (by simpa using by region)
  have frame4 : ReaderFrame r v (readLE m (r 4) 8) m4 := by
    have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
    constructor <;> x_fact
  have wide : Since H [] [(a, 32), (r 4 - 4920#64, 4920)] 1 m m1 :=
    both.parts (by simp [Part.refl])
  have all : Since H [] [(a, 32), (r 4 - 4920#64, 4920)] 1 m m4 :=
    (((wide.trans step2 (by simp) (by
      simpa using ⟨.inr block.fresh, .inl (.inr (by region))⟩)).inside step3.free
      (by simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩)).inside step4
      (by simpa [Covered] using .inr (by region))).less (by omega)
  have block4 : RowBlock H m (q 0) 144 m4 := ((block.since step2).since step3).since step4
  have inner : Part (r 4 - 72#64, 4) (r 4 - 4920#64, 4928) := by region
  have feed4 := feed2.since step4 (fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact one.mono inner)
    (fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact two.mono inner)
  have part : Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) := by region
  have pair4 : PairAt (user p) H (r 7) a m4 := PairAt.since ⟨pairShown, pairTaken, target⟩ all
    (by simpa using ⟨eight, four.mono part⟩)
  refine .done (.inl ⟨q 0, ver, _, decoded, by simp; omega, rfl, rfl,
    ⟨env, frame4, feed4, pair4, all, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      versioned⟩, block4, by x_fact, by x_fact, by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩,
    ⟨by x_fact, by x_fact, by x_fact⟩⟩)

end BtcLean.Impl.ISA.X86.Parse
