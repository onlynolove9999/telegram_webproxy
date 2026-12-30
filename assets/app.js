(function () {
  'use strict';
  var TIPS = window.TIPS || [];
  var PAGE = 39, cat = '';
  var grid = document.getElementById('grid');
  var empty = document.getElementById('empty');
  var q = document.getElementById('q');
  var d = new Date();
  document.getElementById('today').textContent =
    d.getFullYear() + '年' + (d.getMonth() + 1) + '月' + d.getDate() + '日';
  document.getElementById('total').textContent = TIPS.length;

  function shuffled(a) {
    a = a.slice();
    for (var i = a.length - 1; i > 0; i--) {
      var j = Math.floor(Math.random() * (i + 1));
      var t = a[i]; a[i] = a[j]; a[j] = t;
    }
    return a;
  }
  function esc(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;');
  }
  function render(list) {
    grid.innerHTML = list.map(function (t) {
      return '<article class="card"><span class="tag">' + esc(t[0]) +
        '</span><h3>' + esc(t[1]) + '</h3><p>' + esc(t[2]) + '</p></article>';
    }).join('');
    empty.style.display = list.length ? 'none' : 'block';
  }
  function refresh() {
    var v = q.value.trim();
    var pool = TIPS.filter(function (t) {
      return (!cat || t[0] === cat) && (!v || (t[0] + t[1] + t[2]).indexOf(v) >= 0);
    });
    render(shuffled(pool).slice(0, PAGE));
  }

  var cats = [''].concat(
    TIPS.map(function (t) { return t[0]; })
      .filter(function (v, i, a) { return a.indexOf(v) === i; })
  );
  var filters = document.getElementById('filters');
  filters.innerHTML = cats.map(function (c) {
    return '<button type="button" data-cat="' + esc(c) + '"' +
      (c ? '' : ' class="on"') + '>' + (c || '全部') + '</button>';
  }).join('');
  filters.addEventListener('click', function (e) {
    if (e.target.tagName !== 'BUTTON') return;
    cat = e.target.getAttribute('data-cat');
    filters.querySelectorAll('button').forEach(function (b) {
      b.classList.toggle('on', b === e.target);
    });
    refresh();
  });
  q.addEventListener('input', refresh);
  document.getElementById('shuffle').addEventListener('click', refresh);
  document.getElementById('more').addEventListener('click', function () {
    refresh();
    window.scrollTo({ top: 0, behavior: 'smooth' });
  });
  refresh();
})();
