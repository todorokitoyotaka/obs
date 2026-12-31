# Obs の先行研究調査

調査日 2026-12-31。対象は [FRACTRAN の有限手解析](FRACTRAN.md)、[整数除算と剰余類](RESIDUE.md)、[多項式の合成](COMPOSITION.md)、[初期の SKI 観測](README.md)。引用調査の中心は FRACTRAN と算術的な観測である。

## 何を研究上の主張にできるか

現在の一番よい問いは、**どのプログラムを後段に置くと、前段の出力が各整数で割り切れる頻度だけで合成後の観測が決まるか**である。具体的な判定と証明を [係数による合成の条件](OBS_CRITERION.md) にまとめた。

| 主張 | 調査での判断 |
|---|---|
| FRACTRAN を剰余類ごとの有理数倍として表せる | 既知。Conway、Monks、Endrullis らが直接扱う |
| 有限手の係数が固定した整数との gcd だけで決まれば、級数は $\zeta$ と有限ディリクレ多項式の積になる | 既知の $r$-even 関数の特徴付けから直ちに従う。FRACTRAN の場合を含む、より短い導出を下に示す |
| 状態分布を母関数で表し、プログラム合成を線形作用素の合成にする | 既知の枠組み。確率プログラムの生成関数意味論が特に近い |
| 入力分布を「倍数の上の一様分布」の有限符号付き和で表し、優先順位付きの各分数から前向き・後ろ向き両方の係数更新を生成する | 今回確認した範囲では同じ一式の記述を特定できなかった。既存の枠組みからの導出可能性が高く、独立した新規性は未確定 |
| 全係数だけで更新できる後段を必要十分条件で分類する | 研究候補。$r$-even 性と等差数列による反例を組み合わせる。多項式・剰余類ごとの多項式に対する分類は今回の導出 |

「L 関数」は発想を表す呼称として使える。一般の Obs に対して現段階で保証している対象はディリクレ級数である。乗法性が崩れる実例があり、単一のオイラー積・関数等式・一般の解析接続は前提にできない。

## 1　数論側で直接重なる定理

[Cohen (1955), A Class of Arithmetical Functions](https://doi.org/10.1073/pnas.41.11.939) に遡る $r$-even 関数は $f(n)=f(\gcd(n,r))$ を満たす算術関数である。Cohen への帰属と次の同値条件は [Tóth & Haukkanen (2011), The discrete Fourier transform of r-even functions, §3, Proposition 1](https://arxiv.org/pdf/1009.5281#page=4) で確認した。

$$
f\text{ が }r\text{-even}
\iff (\mu*f)(d)=0 \quad(d\nmid r)
\iff f(n)=\sum_{d\mid\gcd(n,r)}(\mu*f)(d).
$$

ここで $*$ はディリクレ畳み込み。$\Re s>1$ で最後の式を足し上げれば

$$
\sum_{n\ge1}\frac{f(n)}{n^s}=
\zeta(s)\sum_{d\mid r}\frac{(\mu*f)(d)}{d^s}.
$$

従って [fractran.py](fractran.py) の補正 $c$ は $\mu*A$ である。これは同論文の **命題1の系**。同論文 §8 の命題11は関数族の離散フーリエ変換を別の添字で和にしており、Obs への直接の根拠には命題1を使う。

### FRACTRAN への適用と一般化

ここからは本調査での導出。有限個の剰余類上で $F(Dq+j)=a_j q+b_j$、$a_j,b_j\in\mathbb Z$、$a_j\ne0$ とする。入力は全正整数の自然密度で、$A_n=n\Pr(n\mid F(X))$。各枝での一次合同式を数えると

$$
A_n=\frac1D\sum_{j=0}^{D-1}
\gcd(n,|a_j|)\,[\gcd(n,|a_j|)\mid b_j].
$$

これは $r=\mathrm{lcm}_j|a_j|$ に対し $r$-even。FRACTRAN の各分数は分母の最小公倍数を法にすれば枝ごとに固定される。停止枝を恒等写像とすれば傾きは常に非零で、有限回の合成でも枝を細分すれば同じ形が保たれる。これで有限補正の存在まで導ける。定数ゼロの枝があるとその枝の寄与は $n/D$ であり、有界性は失われる。

この導出で扱える範囲は FRACTRAN より広い。対して実装の利点は全剰余類を展開せずに操作できること。存在の証明、表現のサイズ、アルゴリズムの計算量は別々に評価する必要がある。

## 2　計算モデルと剰余類の先行研究

| 文献と確認箇所 | 既存の結果と Obs との関係 |
|---|---|
| [Conway (1987), FRACTRAN, pp. 4–26](https://gwern.net/doc/cs/computable/1987-conway.pdf) | 分数の優先選択、素数指数のレジスタ解釈、加算、万能性。原著にも指数を移す加算がある。Obs では入力全体を自然密度で重み付けする |
| [Monks (2002), 3x+1 Minus the +, pp. 48–49](https://dmtcs.episciences.org/articles/297/download#page=2) | FRACTRAN を剰余類ごとの有理数倍の写像に変換する。分母の最小公倍数を使う手順まで具体的に重なる |
| [Endrullis, Grabmayer & Hendriks (2009), Complexity of Fractran and Productivity, §2](https://arxiv.org/pdf/0903.4366#page=5) | 定義2.1の部分写像、定理2.2の一様停止問題の $\Pi^0_2$ 完全性と Collatz 型写像への変換。有限手で閉じた式が出ても無制限の停止判定には移せない |
| [Kohl, On Conjugates of Collatz-Type Mappings, §1](https://stefan-kohl.github.io/articles/monoconj.pdf) | 剰余類ごとにアフィンとなる写像を RCWA と呼ぶ。枝自体をアフィンにする法と、Obs が出力の法ごとに求める最小入力周期は異なる |
| [Carelli (ICALP 2026), Loop Termination and Generalized Collatz Sequences](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.175) | 一変数の線形制約ループと一般化 Collatz 列の停止性の接点。決定可能性に関する結論には予想に依存する部分がある |

### 剰余類上の確率・測度

[Matthews & Watts (1985)](https://doi.org/10.4064/aa-45-1-29-42) は法を固定した遷移行列、[Leigh (1986)](https://doi.org/10.4064/aa-46-2-125-143) は異なる法の剰余類を状態に含む Markov 連鎖を扱った。詳しい照合は [Lagarias の注釈付き文献表、項目114・124](https://arxiv.org/pdf/math/0309224#page=44) に基づく。[Matthews (1992)](https://doi.org/10.4064/cm-63-2-191-202) は副有限整数上に写像を拡張してエルゴード的な Borel 測度を構成した。

このため「法を変える」「副有限整数上で分布を見る」ことにも先例がある。Obs が固定するのは一様な初期分布・実行手数・出力が0になる剰余類である。一つの整数からの長期軌道の訪問頻度や、不変測度を求める問題とは問いが異なる。

## 3　プログラム意味論で最も近い先例

追記として、[Chen ほか、§5 の Lemma 3](https://arxiv.org/pdf/2205.01449#page=14) の二階確率母関数と [入力の指数を一つ記録した Obs](TAGGED.md) を比較した。入力の情報を明示的に保存すると、後段を係数だけで扱う際に問題となる出力分布の一致を解消できる場合がある。

[Klinkenberg ほか (2020), Generating Functions for Probabilistic Programs, Theorems 4–5](https://arxiv.org/pdf/2007.06327#page=9) は形式的冪級数による分布変換の線形性と Kozen の意味論との関係を示す。[Chen ほか (CAV 2022), Does a Program Yield the Right Distribution?, Table 2, Theorem 1](https://arxiv.org/pdf/2205.01449#page=8) は矩形条件を持つ ReDiP 言語で、ループのないプログラムが有理型の確率母関数を保つことを証明する。

両論文を Obs と比較するには、FRACTRAN を有限個の素数の指数ベクトルに移すとよい。分母で割れるかは各座標の定数下限の連言、分数の適用は定数ベクトルの加減算、優先順位は条件の入れ子になる。手数を有限に固定すればループを展開でき、ReDiP の対象に入る。

**具体的な対応**　プログラムに出現する素数の集合を $S$ とする。自然密度から得る初期指数は独立な幾何分布で、入力の確率母関数 $G_0$ と出力 $G_k$ は

$$
G_0(z)=\prod_{p\in S}\frac{1-1/p}{1-z_p/p},\qquad
G_k(z)=G_0(z)\sum_d w_d\prod_{p\in S}z_p^{v_p(d)}.
$$

右の式はプロジェクトの符号付き分布 $\sum_d w_d U_d$ を母関数に直したもの。$U_d$ は $dX$ の分布なので指数を定数分だけ平行移動する。有限手でこの形が保たれることは [FRACTRAN.md §3](FRACTRAN.md) の規則から従う。ReDiP の有理性一般と比べ、ここでは分母を初期のものに固定できる。既存論文の一般定理だけで、この固定分母や補正係数への変換を同じ形で述べているとは読めない。

研究上の比較対象はこの $G_k/G_0$ と、実装の $c_m=\varphi(m)\sum_{m\mid d}w_d$。どちらも有限表示で可逆に変換できる。したがって表現の違いに加えて、計算に必要な項数や後段の合成コストを比較する価値がある。

## 4　似た名前の級数や作用素が何を数えているか

| 研究 | 観測しているもの | Obs と比較する際の注意 |
|---|---|---|
| [Meinardus (2001), Some Analytic Aspects Concerning the Collatz Problem](https://madoc.bib.uni-mannheim.de/1608/) | ディリクレ級数の空間の線形方程式と Collatz 予想の関係 | 索引の要旨まで確認。本文の取得に制限があり、作用素が一致するとの判断は保留 |
| [Hateley (2026), The Collatz Conjecture and the Spectral Calculus for Arithmetic Dynamics, v6](https://www.preprints.org/manuscript/202511.1440/v6) | 逆像への重み付き作用素とディリクレ変換 | 未査読。逆像ごとの重みと、全入力に対する出力の倍数密度を区別する。スペクトルに関する主張は本調査の根拠に使わない |
| [Angermund (2025), A Two-Operator Calculus for Arithmetic-Progression Paths, §6](https://arxiv.org/pdf/2506.19115#page=5) | 偶奇の列を指定した等差数列とその始点の密度 | 固定回数の枝を数える部分に近い。Obs ではその先で出力が $0\bmod n$ となる入力を全枝から合算する |
| [Manin (2009), Renormalization and Computation II](https://arxiv.org/abs/0908.3430) | 停止問題、計算時間の打ち切り、繰り込み | 時間の切り方を比較する背景。Obs の添字 $n$ は法、時間は別パラメータ $k$ |

作用素の一般論では [Brunton ほか (2016)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4769143/) が観測関数の不変部分空間を扱う。Obs の場合、後段 $F$ による引き戻し $h\mapsto h\circ F$ が、倍数指示関数 $h_n(x)=[n\mid x]$ の有限線形結合の空間を保つかが問われる。この空間全体は無限次元。各出力係数が有限個の入力係数に依存することと、固定次元で全時刻を扱えることは別である。

## 5　多項式と初期 SKI 実験

- [Al-Ezeh, Al-Maktry & Frisch, §1, Remark 3.14](https://arxiv.org/pdf/1910.00238#page=7) は Kempner に遡る剰余環上の多項式関数の個数・下降階乗を整理している。法 $2^{16}$ での18点・170ビットはこの理論の具体化。[COMPOSITION.md](COMPOSITION.md) の前後に任意の関数を置く議論が、なぜ全関数を区別する必要があるかを与える。
- [Denef, Report on Igusa’s local zeta function, §1.2](https://numdam.org/item/SB_1990-1991__33__359_0.pdf#page=3) は素数冪における解数のポアンカレ級数と局所ゼータ関数の関係を述べる。Obs で解数を係数にした局所級数は、変数の正規化を合わせて比較する必要がある。枝ごとの平均から一つのオイラー積が得られるとは限らない。
- [Kiselyov, λ to SKI, Semantically](https://okmij.org/ftp/tagless-final/ski.pdf) は意味論による変換を扱う。現行のコンパイラは標準的な括弧抽象を使い、算術演算を外から渡す。SKI 記号のみから除算を導出したわけではない。
- [Bendkowski, Normal-order reduction grammars](https://arxiv.org/abs/1603.01758) は SK 項の正規化手数による計数、[Endrullis ほか, An Introduction to the Clocked Lambda Calculus](https://arxiv.org/abs/1405.7500) は簡約を記録した木を扱う。初期実験は固定した SKI プログラムに引数を与え、弱頭部と手数を観測する。これらの研究に対する独立した網羅調査は今回行っていない。

## 6　研究として優先する順序

1. **合成できる後段の分類。** [命題1・2](OBS_CRITERION.md) の前提は出力の倍数事象の周期性と、等差数列を含む前段のクラス。前段を FRACTRAN に限定したときも同じ必要条件になるかは別の問題。論文化前には算術関数の保存写像、状態集約、抽象解釈の完全性の語彙でも引用追跡を追加する。
2. **実装の比較。** 同じ命令列に対して、全剰余類、素因数指数の区間、符号付き倍数分布、確率母関数で項数・有理数のビット長・実行時間を比較する。単一の加算命令の $2k+1$ 項は一般の最悪計算量を示さない。
3. **停止時の極限。** 追記として [3分数モデルの研究メモ §3](BASIS.md) で、有限 FRACTRAN とその有限制御版について全停止なら未停止密度がゼロに近づくこと、各係数と級数全体の誤差評価を導いた。単一のオイラー積の成立は別の問題として残る。[加算](FRACTRAN.md) では閉形式が得られる。

## 7　調査の再現性と限界

プロジェクトの smb 手順に従い、ローカルの snowball.py で OpenAlex、zbMATH、arXiv の検索と、OpenAlex・Semantic Scholar・OpenCitations を使った引用の追跡を行った。検討した検索語は FRACTRAN、Collatz と Dirichlet series の組合せ、r-even functions など。別途、Web と arXiv の本文検索で周辺用語と以下の文献群を補った。RCWA、一般化 Syracuse、profinite / polyadic integers、generating functions for probabilistic programs、transfer operators、gcd classes、lumpability、Schur の多項式の補題を含む。

| 自動収集 | 新規レコード | 次の引用追跡の起点 |
|---|---:|---:|
| 初回 | 48 | 3 |
| 引用1回目 | 133 | 2 |
| 引用2回目 | 46 | 0 |

索引の重複統合後の計227レコードについて題名を全件確認し、関連候補は要旨・本文を選択して照合した。版違い・雑報・同名異分野も含む。5件を引用追跡の起点、131件を周辺候補、91件を対象外とした。起点は検索を広げるための選択で、研究内容の信頼度の順位ではない。追加の手動調査は227件の集計外で、すべてを再帰的に追跡したわけではない。

Semantic Scholar で2件の DOI 引用検索が404になった。Tóth–Haukkanen は arXiv ID で30件、OpenAlex で16件を取得。Hateley v6 は OpenAlex で2件を取得。データベース間の重複を含むため合計していない。Meinardus の本文にもアクセス制限が残った。以上から、本調査で完全一致例を確認できなかったことは、既発表例がない証明にはならない。

[検索仕様](prior/spec.json) · [候補・判定理由・リンク一覧](prior/screening.tsv) · [検索先別の取得件数と失敗](prior/requests.json)
